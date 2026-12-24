(* Refinement types of lambda_lta (tech report, Fig. 13):

     t     ::= int | bool | ... | t list | alpha          base types
     tau   ::= {v : t | phi} | (x : tau) -> tau            refinement types
     sigma ::= tau | forall (Q : t). sigma                 type schemas

   Abstract refinements (forall Q) are written [(p, q) name : ...] in the .spec
   language.  Representation invariant: in [Arrow (x, a, r)] with a base [a], the
   value variable of [a] is the parameter [x] itself, so [{x : t | phi(x)}] is
   simultaneously the argument's type and the binding of [x] in [r]. *)

open Logic

type btype =
  | BInt
  | BBool
  | BString
  | BChar
  | BUnit
  | BList of btype
  | BNamed of string

type t = Base of string * btype * expr | Arrow of string * t * t

type schema = { kparams : string list; ty : t }

let mono ty = { kparams = []; ty }

let rec bt_str = function
  | BInt -> "int"
  | BBool -> "bool"
  | BString -> "string"
  | BChar -> "char"
  | BUnit -> "unit"
  | BList b -> "[" ^ bt_str b ^ "]"
  | BNamed n -> n

let rec bt_mangle = function
  | BInt -> "Int"
  | BBool -> "Bool"
  | BString -> "Str"
  | BChar -> "Chr"
  | BUnit -> "Unit"
  | BList b -> "L_" ^ bt_mangle b
  | BNamed n -> "T_" ^ n

let sort_of = function BInt -> SInt | BBool -> SBool | b -> SU (bt_mangle b)

(* The (unrefined) shape of a type: its erasure. *)
type shape = SB of btype | SA of shape * shape

let rec shape = function Base (_, b, _) -> SB b | Arrow (_, a, r) -> SA (shape a, shape r)

let rec shape_str = function
  | SB b -> bt_str b
  | SA ((SA _ as a), r) -> "(" ^ shape_str a ^ ") -> " ^ shape_str r
  | SA (a, r) -> shape_str a ^ " -> " ^ shape_str r

let rec result_btype = function Base (_, b, _) -> b | Arrow (_, _, r) -> result_btype r
let rec arity = function Base _ -> 0 | Arrow (_, _, r) -> 1 + arity r
let is_base = function Base _ -> true | Arrow _ -> false

(* free program variables of a type *)
let rec fv_t = function
  | Base (v, _, p) -> SS.remove v (fv p)
  | Arrow (x, a, r) -> SS.union (fv_t a) (SS.remove x (fv_t r))

(* rename the parameter of an argument type (keeping the invariant) *)
let rename_param a x x' =
  match a with Base (v, b, p) when v = x -> Base (x', b, rename x x' p) | _ -> a

(* capture-avoiding substitution of program variables in a type *)
let rec subst_t s t =
  if s = [] then t
  else
    match t with
    | Base (v, b, p) ->
        let s = List.filter (fun (y, _) -> y <> v) s in
        if s = [] then t
        else if SS.mem v (range_fv s) then
          let v' = fresh v in
          Base (v', b, subst ((v, Var v') :: s) p)
        else Base (v, b, subst s p)
    | Arrow (x, a, r) ->
        let x, a, r =
          if SS.mem x (range_fv s) then
            let x' = fresh x in
            (x', rename_param a x x', subst_t [ (x, Var x') ] r)
          else (x, a, r)
        in
        let s' = List.filter (fun (y, _) -> y <> x) s in
        let a' =
          match a with
          | Base (v, b, p) when v = x -> Base (v, b, subst s' p)
          | _ -> subst_t s a
        in
        Arrow (x, a', subst_t s' r)

(* instantiate an abstract refinement inside a type (capture-avoiding w.r.t. the
   value variables and parameters of the type) *)
let rec inst_t p params body t =
  let avoid = SS.diff (fv body) (SS.of_list params) in
  match t with
  | Base (v, b, phi) ->
      if SS.mem v avoid then
        let v' = fresh v in
        Base (v', b, inst_kappa p params body (rename v v' phi))
      else Base (v, b, inst_kappa p params body phi)
  | Arrow (x, a, r) ->
      let x, a, r =
        if SS.mem x avoid then
          let x' = fresh x in
          (x', rename_param a x x', subst_t [ (x, Var x') ] r)
        else (x, a, r)
      in
      Arrow (x, inst_t p params body a, inst_t p params body r)

let inst_all mk t = List.fold_left (fun t (p, (ps, b)) -> inst_t p ps b t) t mk

(* selfification {v : t | phi /\ v = x} (standard T-Var strengthening) *)
let selfify x = function
  | Base (v, b, p) ->
      let v' = if v = x then fresh v else v in
      Base (v', b, mk_and [ rename v v' p; Eq (Var v', Var x) ])
  | t -> t

(* alpha-rename every value variable and parameter of a type to a fresh name *)
let rec freshen t =
  match t with
  | Base (v, b, p) ->
      let v' = fresh v in
      Base (v', b, rename v v' p)
  | Arrow (x, a, r) ->
      let x' = fresh x in
      let a' =
        match a with
        | Base (v, b, p) when v = x -> Base (x', b, rename x x' p)
        | _ -> freshen a
      in
      Arrow (x', a', freshen (subst_t [ (x, Var x') ] r))

let rec to_string t =
  match t with
  | Base (v, b, BoolLit true) -> "{" ^ v ^ " : " ^ bt_str b ^ "}"
  | Base (v, b, p) -> "{" ^ v ^ " : " ^ bt_str b ^ " | " ^ Logic.to_string p ^ "}"
  | Arrow (x, a, r) -> "(" ^ x ^ " : " ^ to_string a ^ ") -> " ^ to_string r

let schema_to_string s =
  (match s.kparams with [] -> "" | ks -> "(" ^ String.concat ", " ks ^ ") ")
  ^ to_string s.ty
