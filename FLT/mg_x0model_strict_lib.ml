(* ========================================================================= *)
(* General lemmas for the places of the model of X_0(N q) that are not fixed *)
(* by the square of Frobenius: values at places of degree 1, the order of a  *)
(* function along a homomorphism of function fields, one-sided regularity on *)
(* a fibre of a regular prolongation, and the Frobenius map on the places    *)
(* of the function field of X_0(N) in characteristic q.                      *)
(*                                                                           *)
(*  - CURVE_ORD_SUB_EQ_0_OF_EVAL_NE: two functions of a place with different *)
(*    values there differ by a unit of the place;                            *)
(*  - CURVE_EVAL_EQ_0_IFF_NONUNIT: at a place of degree 1 the functions with *)
(*    value 0 are the nonunits;                                              *)
(*  - CURVE_PLACE_INV_MEM_OF_NOT_MEM: a function outside a place has its    *)
(*    inverse in it;                                                         *)
(*  - CURVE_ORD_POS_OF_RESTRICT: if U is the preimage of a place w under a   *)
(*    homomorphism j of fields and z has positive order at U, then j z has   *)
(*    positive order at w;                                                   *)
(*  - CHART_FIBRE_FACTOR_PRODUCT, CHART_FIBRE_REGULAR_SIDE: let (w,r) be a   *)
(*    regular prolongation, sd a set of places such that a function of w     *)
(*    that is regular on sd has a residue regular at y. If at every place of *)
(*    sd outside d1 there is a function of w, regular on sd, that vanishes   *)
(*    there and whose residue is a unit at y, then regularity on sd INTER d1 *)
(*    is enough (multiply by a product of such functions over the poles);    *)
(*  - X0_FUNCTION_FIELD_QEXPAND_HOMOMORPHISM, X0_FROB_PLACE_JQ_MEM,          *)
(*    X0_FROB_PLACE_EVAL: in characteristic q the substitution of T^q is an  *)
(*    endomorphism of the function field of X_0(N); the Frobenius image F y  *)
(*    of a place y holds j iff y does; and for g in F y the function g(T^q)  *)
(*    lies in y and has at y the value of g at F y.                          *)
(* No modular curve occurs before the last three theorems.                   *)
(* ========================================================================= *)

let mg_x0model_strict_lib_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := true;;

let mg_x0model_strict_lib_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Values and units at a place.                                              *)
(* ------------------------------------------------------------------------- *)

(* Two functions of a place with different values differ by a unit.          *)
let CURVE_ORD_SUB_EQ_0_OF_EVAL_NE = prove
 (`!k l (h:A->B) w f g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        f IN w /\ g IN w /\
        ~(curve_eval (k,l) h w f = curve_eval (k,l) h w g)
        ==> ~(ring_sub l f g = ring_0 l) /\
            curve_ord l w (ring_sub l f g) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`; `g:B`]
    CURVE_EVAL_CONGR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (f:B) g`] CURVE_PLACE_ORD_NONNEG) THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB] THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(&0 < curve_ord l w (ring_sub l (f:B) g))` THEN
  UNDISCH_TAC `&0 <= curve_ord l w (ring_sub l (f:B) g)` THEN
  INT_ARITH_TAC);;

(* At a place of degree 1 the functions with value 0 are the nonunits.       *)
let CURVE_EVAL_EQ_0_IFF_NONUNIT = prove
 (`!k l (h:A->B) w g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ g IN ring_carrier l
        ==> (g IN w /\ (g = ring_0 l \/ ~(ring_inv l g IN w)) <=>
             g IN w /\ curve_eval (k,l) h w g = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                 `ring_0 k:A`] CURVE_HAS_VALUE_EVAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                 `ring_0 k:A`] CURVE_HAS_VALUE_ORD) THEN
  ASM_SIMP_TAC[RING_0; RING_SUB_RZERO; IN_ELIM_THM] THEN CONV_TAC TAUT);;

(* A function that is not in a place has its inverse there.                  *)
let CURVE_PLACE_INV_MEM_OF_NOT_MEM = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x IN w)
        ==> ring_inv l x IN w`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* Let j be a homomorphism of fields from l' to l and w a place of l whose   *)
(* preimage U is a place of l'.                                              *)
(* A function of positive order at U is mapped to one of positive order at   *)
(* w: its inverse is not in U, so the inverse of its image is not in w.      *)
let CURVE_ORD_POS_OF_RESTRICT = prove
 (`!k l (h:A->B) w (k':C ring) (l':D ring) h' (j:D->B) z.
        curve_place (k,l) h w /\ field l' /\
        ring_homomorphism (l',l) j /\
        curve_place (k',l') h' {x | x IN ring_carrier l' /\ j x IN w} /\
        z IN ring_carrier l' /\
        &0 < curve_ord l' {x | x IN ring_carrier l' /\ j x IN w} z
        ==> &0 < curve_ord l w (j z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `U = {x:D | x IN ring_carrier l' /\ (j:D->B) x IN w}` THEN
  SUBGOAL_THEN `ring_inv l' (z:D) IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:D->B) z IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l':D ring`; `l:B ring`; `j:D->B`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `U:D->bool`;
                 `ring_inv l' (z:D)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `U:D->bool`; `z:D`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(ring_inv l' (z:D) IN U <=> (j:D->B)(ring_inv l' z) IN w)`
  SUBST1_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':D ring`; `l:B ring`; `j:D->B`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l ((j:D->B) z)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(j:D->B) z`] CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < curve_ord l' (U:D->bool) (z:D)` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One-sided regularity on a fibre of a regular prolongation.                *)
(* ------------------------------------------------------------------------- *)

(* If at every place of a finite subset t of sd there is a function of w,    *)
(* regular on sd, that vanishes there and whose residue is a unit at y,      *)
(* then one function does it for all places of t (the product).              *)
let CHART_FIBRE_FACTOR_PRODUCT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y sd.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN sd ==> curve_place (k,l) h P)
        ==> !t. FINITE t
                ==> (!P0. P0 IN t
                          ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                                  curve_ord fb y (r e) = &0 /\
                                  (!P. P IN sd ==> &0 <= curve_ord l P e) /\
                                  &1 <= curve_ord l P0 e) /\
                    t SUBSET sd
                    ==> ?g. g IN w /\ ~(r g = ring_0 fb) /\
                            curve_ord fb y (r g) = &0 /\
                            (!P. P IN sd ==> &0 <= curve_ord l P g) /\
                            (!P. P IN t ==> &1 <= curve_ord l P g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 l:B` THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`]
        CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        CURVE_ORD_1) THEN
      ASM_SIMP_TAC[INT_LE_REFL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P1:B->bool`; `t:(B->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "IH" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (e:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g:B = ring_0 l) /\ ~(e:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb /\ r(e:B) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul l (g:B) e` THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
                   `(r:B->C) g`; `(r:B->C) e`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_ADD_LID];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`;
                   `e:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INT_LE_ADD THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P1:B->bool`; `g:B`;
                   `e:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(INT_ARITH
     `&0 <= (a:int) /\ &1 <= b ==> &1 <= a + b`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:B->bool) IN sd` ASSUME_TAC THENL
     [UNDISCH_TAC `(t:(B->bool)->bool) SUBSET sd` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`;
                   `e:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(INT_ARITH
     `&1 <= (a:int) /\ &0 <= b ==> &1 <= a + b`) THEN
    ASM_SIMP_TAC[]]);;

(* Let a function of w that is regular on sd have a residue regular at y,    *)
(* and let every place of sd outside d1 have a function of w, regular on sd, *)
(* that vanishes there and whose residue is a unit at y. Then a function f   *)
(* of w that is regular on sd INTER d1 has a residue regular at y: its poles *)
(* on sd lie outside d1 and are finite in number; g the product of the lemma *)
(* above for them and n a bound of their orders, g^n f is regular on sd.     *)
let CHART_FIBRE_REGULAR_SIDE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (kb:C ring) y sd d1.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) I y /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> FINITE {P | P IN sd /\ ~(curve_ord l P f = &0)}) /\
        (!f. f IN w /\ (!P. P IN sd ==> f IN P) ==> r f IN y) /\
        (!P0. P0 IN sd /\ ~(P0 IN d1)
              ==> ?e. e IN w /\ ~(r e = ring_0 fb) /\
                      curve_ord fb y (r e) = &0 /\
                      (!P. P IN sd ==> &0 <= curve_ord l P e) /\
                      &1 <= curve_ord l P0 e)
        ==> !f. f IN w /\ (!P. P IN sd INTER d1 ==> f IN P) ==> r f IN y`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2]) THEN
    LABEL_TAC "FIN" (el 3 ths) THEN LABEL_TAC "REG" (el 4 ths) THEN
    LABEL_TAC "FACT" (el 5 ths)) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(r:B->C) f = ring_0 fb` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ ~(f = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `t = {P:B->bool | P IN sd /\ curve_ord l P (f:B) < &0}` THEN
  SUBGOAL_THEN `FINITE(t:(B->bool)->bool) /\ t SUBSET sd`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{P:B->bool | P IN sd /\ ~(curve_ord l P (f:B) = &0)}` THEN
      CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `curve_ord l (P:B->bool) (f:B) < &0` THEN
        INT_ARITH_TAC];
      EXPAND_TAC "t" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P0:B->bool. P0 IN t ==> P0 IN sd /\ ~(P0 IN d1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P0:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`; `f:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[IN_INTER] THEN
    UNDISCH_TAC `curve_ord l (P0:B->bool) (f:B) < &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `kb:C ring`; `y:C->bool`; `sd:(B->bool)->bool`]
   CHART_FIBRE_FACTOR_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:(B->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN
    USE_THEN "FACT" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\P:B->bool. num_of_int(abs(curve_ord l P (f:B)))`;
    `t:(B->bool)->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ ~(g = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (g:B) n IN w /\
    (r:B->C)(ring_pow l g n) = ring_pow fb (r g) n /\
    ring_pow l g n IN ring_carrier l /\ ~(ring_pow l g n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `gn:B = ring_pow l g n` THEN
  SUBGOAL_THEN
   `ring_mul l (gn:B) f IN w /\ ring_mul l gn f IN ring_carrier l /\
    (r:B->C)(ring_mul l gn f) = ring_mul fb (ring_pow fb (r(g:B)) n) (r f)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `ff:B = ring_mul l gn f` THEN
  SUBGOAL_THEN `!P:B->bool. P IN sd ==> (ff:B) IN P` ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gn:B`;
                   `f:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`;
                   `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `(P:B->bool) IN t` THENL
     [SUBGOAL_THEN `&n * &1 <= &n * curve_ord l (P:B->bool) (g:B)`
      MP_TAC THENL
       [MATCH_MP_TAC INT_LE_LMUL THEN ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (has "num_of_int")) THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      MP_TAC(SPEC `abs(curve_ord l (P:B->bool) (f:B))` INT_OF_NUM_OF_INT) THEN
      REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN SUBST1_TAC THEN
      INT_ARITH_TAC;
      SUBGOAL_THEN `&0 <= &n * curve_ord l (P:B->bool) (g:B)` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_MUL THEN ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
      UNDISCH_TAC `~((P:B->bool) IN t)` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "REG" (MP_TAC o SPEC `ff:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
    `ring_mul fb (ring_pow fb ((r:B->C) g) n) (r(f:B))`]
   CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`;
    `ring_pow fb ((r:B->C) g) n`; `(r:B->C) f`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `(r:B->C) g`; `n:num`]
   CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on the places of the function field of X_0(N) over a    *)
(* field of characteristic q.                                                *)
(* ------------------------------------------------------------------------- *)

(* The substitution of T^q is a ring endomorphism of the function            *)
(* field.                                                                    *)
let X0_FUNCTION_FIELD_QEXPAND_HOMOMORPHISM = prove
 (`!(k:A ring) q N.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
        ==> ring_homomorphism(x0_function_field k N,x0_function_field k N)
                             (laurent_qexpand k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) q)
          (ring_carrier(x0_function_field k N)) SUBSET
    ring_carrier(x0_function_field k N)`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field;
              RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND THEN ASM_REWRITE_TAC[]);;

(* The Frobenius image of a place holds j iff the place does: j(T^q) = j^q.  *)
let X0_FROB_PLACE_JQ_MEM = prove
 (`!(k:A ring) q N y.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y
        ==> (modular_jq k IN frob_on_places_geom_level k q N y <=>
             modular_jq k IN y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD; MODULAR_JQ_QEXPAND_CHAR] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `modular_jq (k:A ring)`; `q:num`] CURVE_PLACE_POW_MEM) THEN
  ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
  REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED]);;

(* For g in the Frobenius image F y of a place y, k algebraically closed:    *)
(* g(T^q) lies in y, and its value at y is the value c of g at F y. For g -  *)
(* c has positive order at F y, the preimage of y under the substitution,    *)
(* so g(T^q) - c has positive order at y. (That F y is a place is            *)
(* CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL of                                  *)
(* FLT/modcurve_heckefibregeom.ml; it is an antecedent here, so that         *)
(* this file needs less.)                                                    *)
let X0_FROB_PLACE_EVAL = prove
 (`!(k:A ring) q N y g.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        curve_place (k,x0_function_field k N) (laurent_const k)
          (frob_on_places_geom_level k q N y) /\
        g IN frob_on_places_geom_level k q N y
        ==> laurent_qexpand k q g IN y /\
            curve_eval (k,x0_function_field k N) (laurent_const k) y
              (laurent_qexpand k q g) =
            curve_eval (k,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N y) g`,
  let ffk = `x0_function_field (k:A ring) N` in
  let yv = `y:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fy = `frob_on_places_geom_level (k:A ring) q N y` in
  let gv = `g:((1->num)->A)#((1->num)->A)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; yv]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; fy]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `g IN ring_carrier(x0_function_field (k:A ring) N) /\
    laurent_qexpand k q g IN y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `g IN frob_on_places_geom_level (k:A ring) q N y` THEN
    REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = curve_eval (k:A ring,x0_function_field k N) (laurent_const k)
          (frob_on_places_geom_level k q N y) g` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k:A ring) c IN ring_carrier(x0_function_field k N) /\
    laurent_qexpand k q g IN ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_CHAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; yv;
                 mk_comb(`laurent_qexpand (k:A ring) q`,gv); `c:A`]
    CURVE_HAS_VALUE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; fy; gv; `c:A`]
    CURVE_HAS_VALUE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; ffk; `laurent_const (k:A ring)`; yv; `k:A ring`; ffk;
    `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) q`;
    `ring_sub (x0_function_field (k:A ring) N) g (laurent_const k c)`]
   CURVE_ORD_POS_OF_RESTRICT) THEN
  REWRITE_TAC[GSYM frob_on_places_geom_level] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [ffk; ffk; `laurent_qexpand (k:A ring) q`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [gv; `laurent_const (k:A ring) c`]) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]);;

the_interface := mg_x0model_strict_lib_saved_interface;;
type_invention_error := mg_x0model_strict_lib_saved_tie;;
