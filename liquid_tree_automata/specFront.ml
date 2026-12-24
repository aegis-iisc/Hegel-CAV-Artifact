(* Front end: parse a .spec file with the artifact's own lexer/parser
   (specparser/specLexer.ml, specparser/specParser.ml, speclang/specLang.ml)
   and convert the RelSpec AST into the alphabet F of the engine:
   qualifier signatures, library components (with their refinement-type
   schemas) and the synthesis queries (specs whose name starts with "goal",
   the same convention as sigmabuilder/specElab.ml). *)

open SpecLang
open Logic

exception Unsupported of string

type component = { cname : string; schema : Rtype.schema }

type spec = {
  typenames : string list;
  quals : (string * sort list * sort) list;  (* qualifier q : s1 :-> ... :-> s *)
  components : component list;  (* the library, in file order *)
  goals : (string * Rtype.t) list;  (* the queries, in file order *)
}

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

let rec btype_of_tyd (t : TyD.t) : Rtype.btype =
  match t with
  | TyD.Ty_int -> Rtype.BInt
  | TyD.Ty_bool -> Rtype.BBool
  | TyD.Ty_string -> Rtype.BString
  | TyD.Ty_char -> Rtype.BChar
  | TyD.Ty_unit -> Rtype.BUnit
  | TyD.Ty_list e -> Rtype.BList (btype_of_tyd e)
  | TyD.Ty_alpha a -> Rtype.BNamed (Tyvar.toString a)
  | _ -> unsupported "base type %s" (TyD.toString t)

let sort_of_tyd t = Rtype.sort_of (btype_of_tyd t)

let elem (e : RelLang.elem) =
  match e with
  | RelLang.Int i -> IntLit i
  | RelLang.Bool b -> BoolLit b
  | RelLang.Var v -> Var (Var.toString v)

let rec rexpr (e : RelLang.expr) : expr =
  match e with
  | RelLang.V el -> elem el
  | RelLang.T [ el ] -> elem el
  | RelLang.ADD (a, b) -> Add (rexpr a, rexpr b)
  | RelLang.SUBS (a, b) -> Sub (rexpr a, rexpr b)
  | RelLang.R (RelLang.RInst { rel; _ }, x) ->
      App (RelId.toString rel, [ Var (Var.toString x) ])
  | RelLang.MultiR (RelLang.RInst { rel; _ }, xs) ->
      App (RelId.toString rel, List.map (fun x -> Var (Var.toString x)) xs)
  | RelLang.T _ -> unsupported "tuple/set literal %s" (RelLang.exprToString e)
  | RelLang.X _ | RelLang.U _ | RelLang.D _ ->
      unsupported "set operator in %s" (RelLang.exprToString e)

let bexpr (e : Predicate.BasePredicate.expr) =
  match e with
  | Predicate.BasePredicate.Int i -> IntLit i
  | Predicate.BasePredicate.Bool b -> BoolLit b
  | Predicate.BasePredicate.Var v -> Var (Var.toString v)
  | Predicate.BasePredicate.Str s -> unsupported "string literal <%s>" s

let rec bpred (p : Predicate.BasePredicate.t) =
  match p with
  | Predicate.BasePredicate.Eq (a, b) -> Eq (bexpr a, bexpr b)
  | Predicate.BasePredicate.Gt (a, b) -> Gt (bexpr a, bexpr b)
  | Predicate.BasePredicate.Iff (a, b) -> Iff (bpred a, bpred b)

let binds (bs : TyDBinds.t) =
  List.map (fun (v, t) -> (Var.toString v, sort_of_tyd t)) bs

let rec pred (p : Predicate.t) : expr =
  match p with
  | Predicate.True -> tt
  | Predicate.False -> ff
  | Predicate.Base b -> bpred b
  | Predicate.Rel r -> (
      match r with
      | Predicate.RelPredicate.NEq (a, b) | Predicate.RelPredicate.Eq (a, b) ->
          Eq (rexpr a, rexpr b)
      | Predicate.RelPredicate.Grt (a, b) -> Gt (rexpr a, rexpr b)
      | Predicate.RelPredicate.Sub _ | Predicate.RelPredicate.SubEq _
      | Predicate.RelPredicate.Q _ ->
          unsupported "relational predicate %s" (Predicate.RelPredicate.toString r))
  | Predicate.Not a -> Not (pred a)
  | Predicate.Conj (a, b) -> And [ pred a; pred b ]
  | Predicate.Disj (a, b) -> Or [ pred a; pred b ]
  | Predicate.If (a, b) -> Imp (pred a, pred b)
  | Predicate.Iff (a, b) -> Iff (pred a, pred b)
  | Predicate.Forall (bs, a) -> Forall (binds bs, pred a)
  | Predicate.Exists (bs, a) -> Exists (binds bs, pred a)
  | Predicate.Dot _ -> unsupported "Dot predicate"

let rec rtype (t : RefTy.t) : Rtype.t =
  match t with
  | RefTy.Base (v, td, p) -> Rtype.Base (Var.toString v, btype_of_tyd td, pred p)
  | RefTy.Arrow ((x, a), r) ->
      let x = Var.toString x in
      let a =
        match rtype a with
        | Rtype.Base (v, b, p) -> Rtype.Base (x, b, Logic.rename v x p)
        | a -> a
      in
      Rtype.Arrow (x, a, rtype r)
  | RefTy.Sigma _ | RefTy.Tuple _ -> unsupported "tuple types (use a named pair type)"
  | RefTy.MArrow _ -> unsupported "monadic (effectful) arrow types"
  | RefTy.Uncurried _ -> unsupported "uncurried function types"

let is_goal name = String.length name >= 4 && String.sub name 0 4 = "goal"

let load_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

exception Parse_error of string

let parse_file file : RelSpec.t =
  let s = load_file file in
  SpecLexer.debugFlag := false;
  let lb = Lexing.from_string s in
  try SpecParser.start SpecLexer.token lb
  with e ->
    let p = lb.Lexing.lex_curr_p in
    raise
      (Parse_error
         (Printf.sprintf "%s: parse error near %S (line %d, offset %d): %s" file
            (Lexing.lexeme lb) (!SpecLexer.line + 1) p.Lexing.pos_cnum
            (Printexc.to_string e)))

(* Library types are alpha-renamed apart (fresh value variables and parameters),
   as described in Sec. 10.5 of the tech report ("we also refactor each library
   function specification, alpha-renaming all argument variables"). The goal
   keeps its parameter names (they are the query's program variables), only its
   value variables and the parameters of its higher-order arguments are renamed. *)
let rec freshen_goal (t : Rtype.t) =
  match t with
  | Rtype.Base (v, b, p) ->
      let v' = fresh v in
      Rtype.Base (v', b, Logic.rename v v' p)
  | Rtype.Arrow (x, a, r) ->
      let a = match a with Rtype.Arrow _ -> Rtype.freshen a | _ -> a in
      Rtype.Arrow (x, a, freshen_goal r)

let elaborate (RelSpec.T { typedefs; quals; typespecs; _ }) : spec =
  let typenames =
    List.map (fun (Algebraic.TD { typename; _ }) -> Var.toString typename) typedefs
  in
  let quals =
    List.map
      (fun (RelSpec.Qualifier.Qual { name; shape }) ->
        let ss = List.map sort_of_tyd shape in
        match List.rev ss with
        | res :: rargs -> (Var.toString name, List.rev rargs, res)
        | [] -> unsupported "qualifier %s without a shape" (Var.toString name))
      quals
  in
  let components, goals =
    List.fold_left
      (fun (cs, gs) (RelSpec.TypeSpec.T { name; params; refty; _ }) ->
        let name = Var.toString name in
        let ty = rtype refty in
        if is_goal name then (cs, (name, freshen_goal ty) :: gs)
        else
          let kparams = List.map RelId.toString params in
          ({ cname = name; schema = { Rtype.kparams; ty = Rtype.freshen ty } } :: cs, gs))
      ([], []) typespecs
  in
  { typenames; quals; components = List.rev components; goals = List.rev goals }

let load file = elaborate (parse_file file)
