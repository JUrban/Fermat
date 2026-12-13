(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: AN INSTANCE OF THE COVERING OF   *)
(* X_0(N p) EXISTS AT EVERY PLACE OVER p.                                    *)
(*                                                                           *)
(* k is an algebraically closed field that is algebraic over the rational    *)
(* field through h, N <> 0, p a prime that does not divide N, (v,m) a place  *)
(* of k over p.                                                              *)
(*  MG_IP_INSTANCE_EXISTS_LEVEL   for N <> 2 there are c, d with             *)
(*     mg_ip_instance k h N p (v,m) c d (FLT/mg_ip_defs.ml);                 *)
(*  MG_IP_INSTANCE_EXISTS         the same for every N, p odd.               *)
(* Both rest on the covering of X_0(N q) with its parameters named           *)
(* (X0NQ_COVERING_PARAMETERS of FLT/mg_x0inst_params.ml), the second         *)
(* also on the coordinate datum at the level 2 (IPC_COORDINATE_DATUM of      *)
(* FLT/mg_ip_coord2.ml).                                                     *)
(*                                                                           *)
(* How the proof goes. The residue field of the place is the quotient of v   *)
(* by m with the coset map (MG_IP_SETTING, FLT/mg_ip_inputs.ml), and v       *)
(* is the unit ball of an absolute value                                     *)
(* (QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE, FLT/mg_abv_exists.ml).          *)
(* X0NQ_COVERING_PARAMETERS (FLT/mg_x0inst_params.ml) at q = p gives a       *)
(* place specialization, a prolongation tuple and the covering on the named  *)
(* domains with the two reductions as place maps, the widths, the moduli     *)
(* p^(wd e) and parameters t1 e that the inertia group fixes: these are the  *)
(* witnesses. Of the clauses of mg_ip_instance that are left,                *)
(*  - every element of the inertia group is an automorphism of the covering  *)
(*    over the identity of the residue curve (X0NQ_INERTIA_AUTOMORPHISM,     *)
(*    FLT/mg_x0inst_auto.ml), hence inertial in the form with the depth      *)
(*    (CURVE_COVER_INERTIAL_DEPTH_OF_AUTOMORPHISM);                          *)
(*  - at N = 2 the coordinates of mm - 1 fibres are the coordinate datum,    *)
(*    and the inertia group keeps the first chart with its residues          *)
(*    (X0NQ_CHART_INERTIA, FLT/mg_x0inst_charts.ml).                         *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_x0inst_params.ml X0NQ_COVERING_PARAMETERS; it brings             *)
(*                                X0NQ_CHART_INERTIA and MG_X8_SPECL_TAC     *)
(*   FLT/mg_ip_coord2.ml     IPC_COORDINATE_DATUM                            *)
(*   FLT/mg_x0inst_auto.ml   X0NQ_INERTIA_AUTOMORPHISM (it brings            *)
(*                                FLT/mg_x0inst_auto_base.ml)                *)
(*   FLT/mg_abv_exists.ml    QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE         *)
(*   FLT/mg_ip_inputs.ml     MG_IP_SETTING,                                  *)
(*                                CURVE_COVER_INERTIAL_DEPTH_OF_AUTOMORPHISM *)
(*   FLT/mg_ip_defs.ml       mg_ip_instance                                  *)
(* The numeral priorities are set before the fifth line, so that every       *)
(* file is read under the priorities of a fresh load of the line that brings *)
(* it. The file pins the numeral priorities after its needs lines and        *)
(* restores the interface and the type invention flag at its end.            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

let mg_ip_exists_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_params.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_coord2.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_auto_base.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := mg_ip_exists_saved_tie;;

let mg_ip_exists_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The common proof, for a goal with the variables k, h, N, p, v, m whose    *)
(* antecedent is among the assumptions. The argument says whether the clause *)
(* at N = 2 is to be proved: it is not when N = 2 is excluded by an          *)
(* assumption (the clause is then rewritten away).                           *)
(* ------------------------------------------------------------------------- *)

let MG_IP_EXISTS_TAC (two:bool) : tactic =
  let kr =
    Xf("quotient_ring",[Xf("subring_generated",[Xv "k"; Xv "v"]); Xv "m"])
  and rd =
    Xf("ring_coset",[Xf("subring_generated",[Xv "k"; Xv "v"]); Xv "m"]) in
  let named (s:string) : tactic = fun (asl,w) ->
    EXISTS_TAC (find (fun x -> fst(dest_var x) = s)
                     (freesl (w::map (concl o snd) asl))) (asl,w) in
  (* the residue field and the absolute value *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS(funpow 7 CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `abv:A->real` STRIP_ASSUME_TAC) THEN
  (* the covering with its parameters *)
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`; `k:A ring`;
    `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
    `ring_coset (subring_generated (k:A ring) v) m`; `abv:A->real`]
   X0NQ_COVERING_PARAMETERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
      ["ps",0; "pt",1; "cov",2; "ad",3; "qe",4; "tf",6]) THEN
  (* the witnesses: the domains, the place maps and the data of the covering *)
  USE_THEN "cov" (fun cov ->
    let args = snd(strip_comb(concl cov)) in
    let abv = fst(dest_pair(snd(dest_pair(el 2 args)))) in
    let dom1,x1 = dest_pair(el 5 args) and dom2,x2 = dest_pair(el 7 args) in
    EXISTS_TAC (mk_pair(mk_pair(dom1,snd(dest_pair x1)),
                        mk_pair(dom2,snd(dest_pair x2)))) THEN
    EXISTS_TAC (mk_pair(abv,mk_pair(el 4 args,mk_pair(el 6 args,
                  mk_pair(el 8 args,mk_pair(el 9 args,
                    fst(dest_pair(el 10 args))))))))) THEN
  REWRITE_TAC[mg_ip_instance] THEN
  MAP_EVERY named ["sp"; "sppic"; "redbar"; "iota"; "r1"; "r2"] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   ([(* the places of strict type lie in the domains *)
     REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN SIMP_TAC[];
     REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN SIMP_TAC[];
     (* the annuli *)
     ASM_SIMP_TAC[];
     (* the inertia group: inertial in the form with the depth *)
     X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
     USE_THEN "cov" (fun cov -> MATCH_MP_TAC(MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ]
          CURVE_COVER_INERTIAL_DEPTH_OF_AUTOMORPHISM) cov)) THEN
     W(fun (asl,w) ->
       let xt = snd(dest_pair(el 10 (snd(strip_comb w)))) in
       MG_X8_SPECL_TAC
        [kr; Xv "k"; Xv "h"; Xv "N"; Xv "p"; Xv "v"; Xv "m"; rd;
         Xv "abv"; Xv "sp"; Xv "sppic"; kr; rd; Xv "redbar";
         Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm";
         Xv "adom"; Xv "xs"; Xt xt; Xv "sg"] X0NQ_INERTIA_AUTOMORPHISM) THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]] @
    (if two then
      [(* the clause at N = 2: the coordinate datum, and the first chart *)
       (* under the inertia group                                        *)
       DISCH_THEN SUBST_ALL_TAC THEN
       MG_X8_SPECL_TAC
        [Xv "k"; Xv "h"; Xv "p"; Xv "v"; Xv "m"; Xv "sp"; Xv "sppic";
         Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2";
         Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs";
         Xv "abv"] IPC_COORDINATE_DATUM THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
       REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
       STRIP_TAC THEN MAP_EVERY named ["t"; "ys"; "ts"] THEN
       ASM_REWRITE_TAC[] THEN
       REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
       MG_X8_SPECL_TAC
        [kr; Xv "k"; Xv "h"; Xt `2`; Xv "p"; Xv "v"; Xv "m"; rd;
         kr; rd; Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1";
         Xv "w2"; Xv "r2"; Xv "sg"; Xv "f"] X0NQ_CHART_INERTIA THEN
       ASM_REWRITE_TAC[] THEN SIMP_TAC[]]
     else []) @
    [(* the widths *)
     ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An instance at every level, p odd.                                        *)
(* ------------------------------------------------------------------------- *)

let MG_IP_INSTANCE_EXISTS = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> ?c d. mg_ip_instance k h N p (v,m) c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MG_IP_EXISTS_TAC true);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_exists_saved_interface;;
type_invention_error := mg_ip_exists_saved_tie;;
