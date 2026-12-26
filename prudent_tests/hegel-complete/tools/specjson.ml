(* specjson: parse a Hegel .spec file with the artifact's own lexer/parser
   (specparser/specLexer.ml, specparser/specParser.ml) and print the AST as JSON.

   Usage: specjson <file.spec>
   Exit code 0 and JSON on stdout on success; exit code 1 and a one-line
   {"error": ...} object (with line/column) on a lexing or parsing failure.

   Built by tools/build_specjson.sh; consumed by tools/check.py. *)

open SpecLang

let esc s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let obj kvs =
  "{" ^ String.concat "," (List.map (fun (k, v) -> esc k ^ ":" ^ v) kvs) ^ "}"

let arr xs = "[" ^ String.concat "," xs ^ "]"
let str s = esc s

let rec tyd (t : TyD.t) =
  match t with
  | TyD.Ty_int -> obj [ ("k", str "int") ]
  | TyD.Ty_bool -> obj [ ("k", str "bool") ]
  | TyD.Ty_string -> obj [ ("k", str "string") ]
  | TyD.Ty_char -> obj [ ("k", str "char") ]
  | TyD.Ty_unit -> obj [ ("k", str "unit") ]
  | TyD.Ty_float -> obj [ ("k", str "float") ]
  | TyD.Ty_heap -> obj [ ("k", str "heap") ]
  | TyD.Ty_unknown -> obj [ ("k", str "unknown") ]
  | TyD.Ty_list e -> obj [ ("k", str "list"); ("e", tyd e) ]
  | TyD.Ty_ref e -> obj [ ("k", str "ref"); ("e", tyd e) ]
  | TyD.Ty_alpha a -> obj [ ("k", str "named"); ("n", str (Tyvar.toString a)) ]
  | TyD.Ty_arrow (a, b) -> obj [ ("k", str "arrow"); ("a", tyd a); ("b", tyd b) ]
  | TyD.Ty_tuple ts -> obj [ ("k", str "tuple"); ("ts", arr (List.map tyd ts)) ]
  | TyD.Ty_alg _ -> obj [ ("k", str "alg") ]

let relelem (e : RelLang.elem) =
  match e with
  | RelLang.Int i -> obj [ ("k", str "int"); ("v", string_of_int i) ]
  | RelLang.Bool b -> obj [ ("k", str "bool"); ("v", string_of_bool b) ]
  | RelLang.Var v -> obj [ ("k", str "var"); ("v", str (Var.toString v)) ]

let rec inst (RelLang.RInst { rel; args; _ }) =
  obj [ ("rel", str (RelId.toString rel)); ("args", arr (List.map inst args)) ]

let rec rexpr (e : RelLang.expr) =
  let bin k a b = obj [ ("k", str k); ("a", rexpr a); ("b", rexpr b) ] in
  match e with
  | RelLang.V el -> obj [ ("k", str "atom"); ("e", relelem el) ]
  | RelLang.T els -> obj [ ("k", str "tuple"); ("es", arr (List.map relelem els)) ]
  | RelLang.X (a, b) -> bin "cross" a b
  | RelLang.U (a, b) -> bin "union" a b
  | RelLang.D (a, b) -> bin "diff" a b
  | RelLang.ADD (a, b) -> bin "add" a b
  | RelLang.SUBS (a, b) -> bin "sub" a b
  | RelLang.R (ie, v) ->
      obj [ ("k", str "app"); ("q", inst ie); ("args", arr [ str (Var.toString v) ]) ]
  | RelLang.MultiR (ie, vs) ->
      obj
        [ ("k", str "app"); ("q", inst ie);
          ("args", arr (List.map (fun v -> str (Var.toString v)) vs)) ]

let bexpr (e : Predicate.BasePredicate.expr) =
  match e with
  | Predicate.BasePredicate.Int i -> obj [ ("k", str "int"); ("v", string_of_int i) ]
  | Predicate.BasePredicate.Bool b -> obj [ ("k", str "bool"); ("v", string_of_bool b) ]
  | Predicate.BasePredicate.Str s -> obj [ ("k", str "str"); ("v", str s) ]
  | Predicate.BasePredicate.Var v -> obj [ ("k", str "var"); ("v", str (Var.toString v)) ]

let rec bpred (p : Predicate.BasePredicate.t) =
  match p with
  | Predicate.BasePredicate.Eq (a, b) -> obj [ ("k", str "beq"); ("a", bexpr a); ("b", bexpr b) ]
  | Predicate.BasePredicate.Gt (a, b) -> obj [ ("k", str "bgt"); ("a", bexpr a); ("b", bexpr b) ]
  | Predicate.BasePredicate.Iff (a, b) -> obj [ ("k", str "biff"); ("a", bpred a); ("b", bpred b) ]

let rpred (p : Predicate.RelPredicate.t) =
  let bin k a b = obj [ ("k", str k); ("a", rexpr a); ("b", rexpr b) ] in
  match p with
  | Predicate.RelPredicate.NEq (a, b) -> bin "numeq" a b
  | Predicate.RelPredicate.Eq (a, b) -> bin "eq" a b
  | Predicate.RelPredicate.Sub (a, b) -> bin "subset" a b
  | Predicate.RelPredicate.SubEq (a, b) -> bin "subseteq" a b
  | Predicate.RelPredicate.Grt (a, b) -> bin "gt" a b
  | Predicate.RelPredicate.Q a -> obj [ ("k", str "q"); ("a", rexpr a) ]

let binds bs =
  arr (List.map (fun (v, t) -> arr [ str (Var.toString v); tyd t ]) bs)

let rec pred (p : Predicate.t) =
  let bin k a b = obj [ ("k", str k); ("a", pred a); ("b", pred b) ] in
  match p with
  | Predicate.True -> obj [ ("k", str "true") ]
  | Predicate.False -> obj [ ("k", str "false") ]
  | Predicate.Base b -> bpred b
  | Predicate.Rel r -> rpred r
  | Predicate.Not a -> obj [ ("k", str "not"); ("a", pred a) ]
  | Predicate.Conj (a, b) -> bin "and" a b
  | Predicate.Disj (a, b) -> bin "or" a b
  | Predicate.If (a, b) -> bin "imp" a b
  | Predicate.Iff (a, b) -> bin "iff" a b
  | Predicate.Dot (a, b) -> bin "dot" a b
  | Predicate.Forall (bs, a) -> obj [ ("k", str "forall"); ("bs", binds bs); ("a", pred a) ]
  | Predicate.Exists (bs, a) -> obj [ ("k", str "exists"); ("bs", binds bs); ("a", pred a) ]

let rec refty (t : RefTy.t) =
  match t with
  | RefTy.Base (v, t, p) ->
      obj [ ("k", str "base"); ("v", str (Var.toString v)); ("t", tyd t); ("p", pred p) ]
  | RefTy.Arrow ((x, a), r) ->
      obj [ ("k", str "arrow"); ("x", str (Var.toString x)); ("a", refty a); ("r", refty r) ]
  | RefTy.Sigma fs ->
      obj
        [ ("k", str "sigma");
          ("fs", arr (List.map (fun (x, t) -> arr [ str (Var.toString x); refty t ]) fs)) ]
  | RefTy.Tuple ts -> obj [ ("k", str "tuple"); ("ts", arr (List.map refty ts)) ]
  | RefTy.MArrow (_, pre, (x, t), post) ->
      obj
        [ ("k", str "marrow"); ("pre", pred pre); ("x", str (Var.toString x));
          ("t", refty t); ("post", pred post) ]
  | RefTy.Uncurried (args, r) ->
      obj
        [ ("k", str "uncurried");
          ("args", arr (List.map (fun (x, t) -> arr [ str (Var.toString x); refty t ]) args));
          ("r", refty r) ]

let () =
  let f = Sys.argv.(1) in
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  SpecLexer.debugFlag := false;
  let lb = Lexing.from_string s in
  match SpecParser.start SpecLexer.token lb with
  | RelSpec.T { typedefs; quals; typespecs; preds; reldecs; primdecs } ->
      let tds =
        List.map
          (fun (Algebraic.TD { typename; constructors }) ->
            obj
              [ ("name", str (Var.toString typename));
                ("ncons", string_of_int (List.length constructors)) ])
          typedefs
      in
      let qs =
        List.map
          (fun (RelSpec.Qualifier.Qual { name; shape }) ->
            obj [ ("name", str (Var.toString name)); ("shape", arr (List.map tyd shape)) ])
          quals
      in
      let ts =
        List.map
          (fun (RelSpec.TypeSpec.T { name; params; refty = rt; isAssume }) ->
            obj
              [ ("name", str (Var.toString name));
                ("params", arr (List.map (fun p -> str (RelId.toString p)) params));
                ("assume", string_of_bool isAssume); ("ty", refty rt) ])
          typespecs
      in
      print_string
        (obj
           [ ("typedefs", arr tds); ("quals", arr qs); ("specs", arr ts);
             ("nformulas", string_of_int (List.length preds));
             ("nreldecs", string_of_int (List.length reldecs));
             ("nprimdecs", string_of_int (List.length primdecs)) ]);
      print_newline ()
  | exception e ->
      let p = lb.Lexing.lex_curr_p in
      print_string
        (obj
           [ ("error", str (Printexc.to_string e)); ("line", string_of_int (!SpecLexer.line + 1));
             ("offset", string_of_int p.Lexing.pos_cnum);
             ("near", str (Lexing.lexeme lb)) ]);
      print_newline ();
      exit 1
