(* ========================================================================= *)
(* Double cosets of SL2(Z) and the rows of a plane of torsion: counting      *)
(* lemmas for the places of a modular function field over a point of the     *)
(* j-line.                                                                   *)
(*                                                                           *)
(* A map f on a group G that is constant on the left cosets a x of a         *)
(* subgroup gm and on the products x z, z in a set ks holding the unit,      *)
(* takes at most as many values as there are double cosets gm x ks           *)
(* (GROUP_DOUBLE_COSETS_CARD_GE); invariance under one element z gives       *)
(* invariance under its integer powers (GROUP_MUL_ZPOW_INVARIANT). A row     *)
(* (c,d) that is unimodular modulo m is the bottom row modulo m of a matrix  *)
(* of SL2(Z) (SL2Z_BOTTOM_ROW_MOD), and the double cosets of a subgroup of   *)
(* finite index are finitely many (SL2Z_DOUBLE_COSETS_FINITE).               *)
(*                                                                           *)
(* The plane: an abelian group G with elements P, Q whose combinations       *)
(* P^i Q^j are equal exactly when the exponents are congruent modulo n       *)
(* (the n-torsion of an elliptic curve with a basis:                         *)
(* EC_TORSION_BASIS_PLANE). To a matrix x of SL2(Z) belongs the point        *)
(* P^c Q^d of its bottom row (c,d). It has order n                           *)
(* (TORSION_PLANE_ROW_ORDER); every element of order n of the plane is       *)
(* such a point (TORSION_PLANE_ROW_EXISTS); the point of g x, g in           *)
(* Gamma_H(n), is the h-th power of the point of x for some h in H           *)
(* (TORSION_PLANE_ROW_GAMMAH); the point of -x is the inverse                *)
(* (TORSION_PLANE_ROW_NEG); an endomorphism that acts on the row vectors     *)
(* as the multiplication by -z from the right sends the point of x to the    *)
(* inverse of the point of x z (TORSION_PLANE_ROW_HOM).                      *)
(* ========================================================================= *)

let mg_ram_cosets_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/mg_rb_frobenius.ml";;
type_invention_error := true;;

let mg_ram_cosets_saved_interface = !the_interface;;
prioritize_real();; prioritize_num();; prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* A map that is constant on the double cosets gm x ks takes at most as      *)
(* many values as there are double cosets.                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSETS_CARD_GE = prove
 (`!G (gm:A->bool) ks (f:A->B) s.
        gm subgroup_of G /\ group_id G IN ks /\
        FINITE {group_setmul G (right_coset G gm x) ks |
                x | x IN group_carrier G} /\
        (!a x. a IN gm /\ x IN group_carrier G
               ==> f(group_mul G a x) = f x) /\
        (!x z. x IN group_carrier G /\ z IN ks
               ==> f(group_mul G x z) = f x) /\
        (!w. w IN s ==> ?x. x IN group_carrier G /\ f x = w)
        ==> CARD s <=
            CARD {group_setmul G (right_coset G gm x) ks |
                  x | x IN group_carrier G}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "sub idk fin inva invz onto" THEN
  SUBGOAL_THEN
   `!x y:A. y IN group_setmul G (right_coset G gm x) ks <=>
            ?a z. a IN gm /\ z IN ks /\
                  y = group_mul G (group_mul G a x) z`
   (LABEL_TAC "mem") THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G /\
            group_setmul G (right_coset G gm x) ks =
            group_setmul G (right_coset G gm y) ks
            ==> (f:A->B) x = f y`
   (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_setmul G (right_coset G gm x) ks`
    MP_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD(IMAGE (\d. (f:A->B)
                    (@x. x IN group_carrier G /\
                         d = group_setmul G (right_coset G gm x) ks))
               {group_setmul G (right_coset G gm x) ks |
                x | x IN group_carrier G})` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  REMOVE_THEN "onto" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_setmul G (right_coset G gm (x:A)) ks` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "key" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

(* Invariance under the multiplication by z from the right gives invariance  *)
(* under the multiplication by every integer power of z.                     *)

let GROUP_MUL_ZPOW_INVARIANT = prove
 (`!G (f:A->B) z.
        z IN group_carrier G /\
        (!x. x IN group_carrier G ==> f(group_mul G x z) = f x)
        ==> !n x. x IN group_carrier G
                  ==> f(group_mul G x (group_zpow G z n)) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G /\
        (!x. x IN group_carrier G ==> (f:A->B)(group_mul G x y) = f x)
        ==> !n x. x IN group_carrier G
                  ==> f(group_mul G x (group_pow G y n)) = f x`
   (LABEL_TAC "pow") THENL
   [GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_RID] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THENL
   [REMOVE_THEN "pow" (MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "pow" (MP_TAC o SPEC `group_inv G (z:A)`) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_POW] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G x (group_inv G (z:A))`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN(fun th -> SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* For FLT/mf_gamma0counts.ml: a row that is unimodular modulo m is the      *)
(* bottom row modulo m of a matrix of SL2(Z); and for FLT/mf_gammah.ml:      *)
(* the double cosets of a subgroup of finite index are finitely many.        *)
(* ------------------------------------------------------------------------- *)

let SL2Z_BOTTOM_ROW_MOD = prove
 (`!m c d. (?u v. (c * u + d * v == &1) (mod &m))
           ==> ?x. x IN group_carrier modular_group /\
                   (x$2$1 == c) (mod &m) /\ (x$2$2 == d) (mod &m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `v:int`; `--u:int`; `c:int`; `d:int`]
    SL2Z_MOD_SURJECTIVE) THEN
  ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; MESON_TAC[]]);;

let SL2Z_DOUBLE_COSETS_FINITE = prove
 (`!(gm:mat2->bool) ks.
        FINITE(group_cosets modular_group gm)
        ==> FINITE
            {group_setmul modular_group (right_coset modular_group gm x) ks |
                    x IN group_carrier modular_group}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\c. group_setmul modular_group c ks)
      (group_cosets modular_group gm)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; group_cosets] THEN
  X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
  EXISTS_TAC `right_coset modular_group gm (x:mat2)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:mat2` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rows of a plane of torsion (beside the TORSION_PLANE_ lemmas of       *)
(* FLT/mg_rb_frobenius.ml). G is an abelian group, P and Q are               *)
(* independent modulo n (P^i Q^j = P^i' Q^j' exactly when the exponents      *)
(* are congruent modulo n); the point of a matrix x of SL2(Z) is P^c Q^d     *)
(* for its bottom row (c,d).                                                 *)
(* ------------------------------------------------------------------------- *)

let TORSION_PLANE_ROW_ORDER = prove
 (`!G (P:A) Q n x.
        abelian_group G /\
        P IN group_carrier G /\ Q IN group_carrier G /\
        (!i j i' j'.
           group_mul G (group_zpow G P i) (group_zpow G Q j) =
           group_mul G (group_zpow G P i') (group_zpow G Q j') <=>
           (i == i') (mod &n) /\ (j == j') (mod &n)) /\
        x IN group_carrier modular_group
        ==> group_element_order G
             (group_mul G (group_zpow G P (x$2$1))
                          (group_zpow G Q (x$2$2))) = n`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `R:A = group_mul G (group_zpow G P c) (group_zpow G Q d)` THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `c:int`; `d:int`; `&m:int`]
    FRC_LIN_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBST1_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`] TORSION_PLANE_ID) THEN
  ASM_REWRITE_TAC[num_divides] THEN EQ_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INTEGER_RULE);;

let TORSION_PLANE_ROW_EXISTS = prove
 (`!G (P:A) Q n R.
        abelian_group G /\
        P IN group_carrier G /\ Q IN group_carrier G /\ ~(n = 0) /\
        (!i j i' j'.
           group_mul G (group_zpow G P i) (group_zpow G Q j) =
           group_mul G (group_zpow G P i') (group_zpow G Q j') <=>
           (i == i') (mod &n) /\ (j == j') (mod &n)) /\
        (!z. z IN group_carrier G /\ group_pow G z n = group_id G
             ==> ?i j. z = group_mul G (group_zpow G P i)
                                       (group_zpow G Q j)) /\
        R IN group_carrier G /\ group_element_order G R = n
        ==> ?x. x IN group_carrier modular_group /\
                R = group_mul G (group_zpow G P (x$2$1))
                                (group_zpow G Q (x$2$2))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab pc qc n0 ind span rc ord" THEN
  USE_THEN "span" (MP_TAC o SPEC `R:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `R:A`] GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
    (LABEL_TAC "req" o SYM))) THEN
  SUBGOAL_THEN `?u v. (i * u + j * v:int == &1) (mod &n)` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP SL2Z_BOTTOM_ROW_MOD) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:mat2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "req" (SUBST1_TAC o SYM) THEN
    USE_THEN "ind" (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[INT_CONG_SYM]] THEN
  ABBREV_TAC `gd = gcd(i:int,gcd(j,&n))` THEN
  SUBGOAL_THEN
   `(gd:int) divides i /\ gd divides j /\ gd divides &n /\
    ?p q r. gd = i * p + j * q + &n * r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gd" THEN REPEAT CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `(gd:int) divides &n` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':int` (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `(&n:int) divides m'` MP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `R:A`; `m':int`] GROUP_ZPOW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `i:int`; `j:int`; `m':int`]
      FRC_LIN_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBST1_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`] TORSION_PLANE_ID) THEN
    USE_THEN "ind" (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `gd * m':int = &n` THEN
    UNDISCH_TAC `(gd:int) divides i` THEN
    UNDISCH_TAC `(gd:int) divides j` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  SUBGOAL_THEN `gd * t:int = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `m':int = &n * t` THEN UNDISCH_TAC `gd * m':int = &n` THEN
    SUBGOAL_THEN `~(&n:int = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; CONV_TAC INT_RING];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p * t:int`; `q * t:int`] THEN
  UNDISCH_TAC `gd * t:int = &1` THEN
  UNDISCH_TAC `gd:int = i * p + j * q + &n * r` THEN
  CONV_TAC INTEGER_RULE);;

(* The point of y x, y in Gamma_H(n), is a power of the point of x with an   *)
(* exponent in H; the point of -x is the inverse of the point of x.          *)

let TORSION_PLANE_ROW_GAMMAH = prove
 (`!G (P:A) Q n H y x.
        abelian_group G /\
        P IN group_carrier G /\ Q IN group_carrier G /\
        (!i j i' j'.
           group_mul G (group_zpow G P i) (group_zpow G Q j) =
           group_mul G (group_zpow G P i') (group_zpow G Q j') <=>
           (i == i') (mod &n) /\ (j == j') (mod &n)) /\
        y IN gammaH n H /\ x IN group_carrier modular_group
        ==> ?h. h IN H /\
                group_mul G
                    (group_zpow G P ((ring_matrix_mul integer_ring y x)$2$1))
                            (group_zpow G Q
                             ((ring_matrix_mul integer_ring y x)$2$2)) =
                group_pow G
                 (group_mul G (group_zpow G P (x$2$1))
                              (group_zpow G Q (x$2$2))) h`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMAH; IN_MODULAR_GROUP_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`;
    `a':int`; `b':int`; `c':int`; `d':int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[FRC_LIN_ZPOW] THEN
  USE_THEN "ind" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(&n:int) divides c` THEN
  UNDISCH_TAC `(d:int == &h) (mod &n)` THEN CONV_TAC INTEGER_RULE);;

let TORSION_PLANE_ROW_NEG = prove
 (`!G (P:A) Q x.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G
        ==> group_mul G (group_zpow G P ((mat2_neg x)$2$1))
                        (group_zpow G Q ((mat2_neg x)$2$2)) =
            group_inv G (group_mul G (group_zpow G P (x$2$1))
                                     (group_zpow G Q (x$2$2)))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TORSION_PLANE_INV]);;

(* An endomorphism psi that acts on the row vectors as the multiplication    *)
(* by -z from the right (psi P and psi Q are the points of the rows of -z)   *)
(* sends the point of x to the inverse of the point of x z.                  *)

let TORSION_PLANE_ROW_HOM = prove
 (`!G (P:A) Q (psi:A->A) (z:mat2).
        abelian_group G /\ group_homomorphism (G,G) psi /\
        P IN group_carrier G /\ Q IN group_carrier G /\
        psi P = group_mul G (group_zpow G P (--(z$1$1)))
                            (group_zpow G Q (--(z$1$2))) /\
        psi Q = group_mul G (group_zpow G P (--(z$2$1)))
                            (group_zpow G Q (--(z$2$2)))
        ==> !(x:mat2). psi (group_mul G (group_zpow G P (x$2$1))
                                 (group_zpow G Q (x$2$2))) =
                group_inv G
                 (group_mul G
                  (group_zpow G P ((ring_matrix_mul integer_ring x z)$2$1))
                              (group_zpow G Q
                               ((ring_matrix_mul integer_ring x z)$2$2)))`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`za:int`; `zb:int`; `zc:int`; `zd:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN
  MP_TAC(ISPECL
   [`G:A group`; `P:A`; `Q:A`; `psi:A->A`;
    `--za:int`; `--zc:int`; `--zb:int`; `--zd:int`] TORSION_PLANE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[TORSION_PLANE_INV] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

the_interface := mg_ram_cosets_saved_interface;;
type_invention_error := mg_ram_cosets_saved_tie;;
