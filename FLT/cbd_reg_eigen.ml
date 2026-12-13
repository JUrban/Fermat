(* ========================================================================= *)
(* The Iwahori operators on a class space: relations, adjoints, eigenvalues. *)
(*                                                                           *)
(* The Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal   *)
(* simple trace formula.                                                     *)
(*                                                                           *)
(* For a number field k, a level lev with bad set s and a prime u of s where *)
(* the level is Iwahori, the constants cbd_iwahori_s k u, cbd_iwahori_om k u *)
(* and cbd_iwahori_u k u (FLT/cbd_defs.ml: integrals of the right            *)
(* translates at u against the indicators of the Iwahori double cosets of    *)
(* the Weyl element and of the normalizing element) act on the class spaces  *)
(* cbd_class_space k s0 xc lev s (cbd_ktypes k) tb. The file proves          *)
(*                                                                           *)
(*   REG_IWAHORI_OPERATORS    (a) they map the class space to itself;        *)
(*       (b) they are linear; (c) S S = (q - 1) S + q, q the norm of u, and  *)
(*       Om Om = xc(uniformizer_idele k u); (d) they commute with conv_op    *)
(*       of the pure test functions whose component at u is a multiple of    *)
(*       the indicator of the Iwahori group; (e) S is self-adjoint and Om    *)
(*       multiplies the weighted pairing by norm(xc(uniformizer_idele k u)); *)
(*       (f) the operators of two different primes commute;                  *)
(*   REG_IWAHORI_EIGENVALUES  for U = S o Om: it maps the class space to     *)
(*       itself; the test function with the regular function of exponent n   *)
(*       at u acts as the n-th power of U after the one with the indicator;  *)
(*       the location of the eigenvalues of U;                               *)
(*   REG_IWAHORI_CHARACTER_UNRAMIFIED  a character with a nonzero member of  *)
(*       a class space of a level that is Iwahori at u is unramified at u;   *)
(*   CBDREG3_EIGEN_CLASS      the eigenvalue statement with the lower bound  *)
(*       norm(xc(uniformizer_idele k u)) <= norm lam pow 2;                  *)
(*   CBDREG3_U_COSET_SUM      U as the sum of the right translates by a      *)
(*       coset system of the double coset of diag(p,1) at u.                 *)
(*                                                                           *)
(* Method: finite sums only. The bridge HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN  *)
(* turns the integrals of the definitions into the action of the Iwahori     *)
(* Hecke algebra of FLT/localgl2iwahori.ml on right invariant                *)
(* functions; coset systems turn the action into sums of right translates;   *)
(* a function on GL2 of the completed field that is invariant under the      *)
(* Iwahori group on both sides has the same sum over a coset system of the   *)
(* double coset of the Weyl element and over its inverses.                   *)
(* The eigenvalues are located by an abstract argument for a hermitian       *)
(* pairing (CBDREG3_EIGEN_ABSTRACT).                                         *)
(*                                                                           *)
(* Statements of other files that the proofs use: GPS_CLASS_MEMBER,          *)
(* GPS_CLASS_SUBSPACE (FLT/cbd_gps_class.ml), GPS_COSET_SYSTEM,              *)
(* GPS_WEIGHTED_INTEGRAL, GPS_CONT_MEMBERS_IPS_SPACE                         *)
(* (FLT/cbd_gps_domain.ml), GPS_LEVEL_CONJUGATE                              *)
(* (FLT/cbd_gps_levels.ml), STF_TRANSLATE_SHRINK                             *)
(* (FLT/cbd_stf_translate.ml), REG_PLACE_IWAHORI,                            *)
(* HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN (FLT/cbd_reg_vanish.ml).              *)
(* ========================================================================= *)
(* Pruned for this repository: 108 of 109 theorems of this file are kept.    *)

let cbd_reg_eigen_saved_tie = !type_invention_error;;
(* The definitions of cyclic base change for GL2 (FLT/cbd_defs.ml,           *)
(* through FLT/cbd_ann_defs.ml), the definitions of                          *)
(* FLT/cbd_gps_defs.ml (the vocabulary of the statements GPS_ and            *)
(* STF_), the Iwahori Hecke algebra of FLT/localgl2iwahori.ml, the           *)
(* coset sums and the unimodularity of GL2 of the adeles.                    *)
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/gl2_unimodular.ml";;
(* General lemmas on the embedding of the local group at a prime, on unit    *)
(* factorizations and on integrals (FLT/cbd_stf_action.ml); test             *)
(* functions, convolution, levels (FLT/cbd_stf_testfn.ml);                   *)
(* GPS_COSET_SYSTEM, GPS_WEIGHTED_INTEGRAL, GPS_CONT_MEMBERS_IPS_SPACE,      *)
(* GPSD_EMBED_HOMOMORPHISM, GPSD_LEVEL_DET_NORM                              *)
(* (FLT/cbd_gps_domain.ml); GPS_CLASS_MEMBER, GPS_CLASS_SUBSPACE             *)
(* (FLT/cbd_gps_class.ml).                                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* REG_PLACE_IWAHORI and HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN (the Iwahori    *)
(* group at a place; the Haar integral against a function that is left       *)
(* invariant under a compact open subgroup).                                 *)
type_invention_error := false;;
needs "FLT/cbd_reg_vanish.ml";;
(* STF_TRANSLATE_SHRINK (the translates of a member are members at a smaller *)
(* level) and GPS_LEVEL_CONJUGATE.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_translate.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
type_invention_error := true;;

let cbd_reg_eigen_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The conjunct of a theorem whose head constant has the given name.         *)

let cbdreg3_conjunct (s:string) (th:thm) =
  find (fun c -> try fst(dest_const(fst(strip_comb(concl c)))) = s
                 with Failure _ -> false) (CONJUNCTS th);;

(* Expand an abbreviation "t = x" (made by ABBREV_TAC) in the goal and drop  *)
(* it from the assumptions.                                                  *)

let CBDREG3_UNABBREV_TAC (s:string) =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = s));;

(* Types of the adeles of k:A ring, of the finite adeles of its ring of      *)
(* integers and of the completions at a prime (parsing only; removed at the  *)
(* end of the file).                                                         *)
new_type_abbrev("reg3_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("reg3_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("reg3_lf",`:(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("reg3_ix",`:num->A->bool`);;
new_type_abbrev("reg3_rs",
 `:(num->A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2`);;

(* ========================================================================= *)
(* The Hecke algebra of a pair (G,u) acts on the functions v on a group H    *)
(* that are right invariant under e(u), e a homomorphism from G to H: the    *)
(* value of the action of f1 on v at g is the convolution of f1 with the     *)
(* slice z |-> v(g * e(z^-1)) of v at g, taken at the identity of G. The     *)
(* slice is left invariant under u, the action is again right invariant, it  *)
(* is multiplicative in f1, the indicator of u acts as the identity and the  *)
(* indicator of a double coset as the sum of the right translates by a       *)
(* coset system; for a Haar measure of G and u open and compact the action   *)
(* is the integral of the right translates against f1, divided by the        *)
(* measure of u.                                                             *)
(* ========================================================================= *)

(* The convolution depends on the values of its second argument on G only.   *)

let HECKE_CONVOLUTION_EQ_RIGHT = prove
 (`!(G:A group) u (r0:R ring) f1 f2 f2' x.
        u subgroup_of G /\ x IN group_carrier G /\
        (!z. z IN group_carrier G ==> f2 z = f2' z)
        ==> hecke_convolution G u r0 f1 f2 x =
            hecke_convolution G u r0 f1 f2' x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hecke_convolution] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y0:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The slice of a right invariant function is left invariant.                *)

let HECKE_ACTION_SLICE_LEFT_INVARIANT = prove
 (`!(G:A group) (H:B group) u (e:A->B) (v:B->complex) gx.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        gx IN group_carrier H
        ==> !y x. y IN u /\ x IN group_carrier G
                  ==> v(group_mul H gx (e(group_inv G (group_mul G y x)))) =
                      v(group_mul H gx (e(group_inv G x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `x:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN group_carrier G ==> (e z:B) IN group_carrier H`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL_ASSOC] THEN
  USE_THEN "inv" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The action at a translate g * e(x^-1) is the convolution with the slice   *)
(* at g, taken at x.                                                         *)

let HECKE_ACTION_SLICE = prove
 (`!(G:A group) (H:B group) u (e:A->B) f1 (v:B->complex) gx x.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        gx IN group_carrier H /\ x IN group_carrier G
        ==> hecke_convolution G u complex_ring f1
              (\z. v(group_mul H (group_mul H gx (e(group_inv G x)))
                                 (e(group_inv G z))))
              (group_id G) =
            hecke_convolution G u complex_ring f1
              (\z. v(group_mul H gx (e(group_inv G z)))) x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hecke_convolution; GROUP_ID] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y0:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  SUBGOAL_THEN `!z:A. z IN group_carrier G ==> (e z:B) IN group_carrier H`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV_INV; GROUP_INV_MUL; GROUP_INV;
               GROUP_MUL_ASSOC]);;

(* The action on a right invariant function is right invariant.              *)

let HECKE_ACTION_RIGHT_INVARIANT = prove
 (`!(G:A group) (H:B group) u (e:A->B) f1 (v:B->complex) gx y.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        f1 IN hecke_functions G u complex_ring /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        gx IN group_carrier H /\ y IN u
        ==> hecke_convolution G u complex_ring f1
              (\z. v(group_mul H (group_mul H gx (e y)) (e(group_inv G z))))
              (group_id G) =
            hecke_convolution G u complex_ring f1
              (\z. v(group_mul H gx (e(group_inv G z)))) (group_id G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `u:A->bool`; `e:A->B`; `f1:A->complex`;
    `v:B->complex`; `gx:B`; `group_inv G (y:A)`] HECKE_ACTION_SLICE) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `complex_ring`; `f1:A->complex`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`;
    `group_inv G (y:A)`; `group_id G:A`]
   HECKE_CONVOLUTION_LEFT_INVARIANT) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_RID; IN_SUBGROUP_INV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HECKE_ACTION_SLICE_LEFT_INVARIANT THEN ASM_REWRITE_TAC[]);;

(* The action is multiplicative: acting with f2 and then with f1 is acting   *)
(* with the convolution of f1 and f2. The function w is the result of the    *)
(* action of f2 on v (given on H only).                                      *)

let HECKE_ACTION_COMPOSE = prove
 (`!(G:A group) (H:B group) u (e:A->B) f1 f2 (v:B->complex) w gx.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        (!x. x IN group_carrier H
             ==> w x = hecke_convolution G u complex_ring f2
                         (\z. v(group_mul H x (e(group_inv G z))))
                         (group_id G)) /\
        gx IN group_carrier H
        ==> hecke_convolution G u complex_ring f1
              (\z. w(group_mul H gx (e(group_inv G z)))) (group_id G) =
            hecke_convolution G u complex_ring
              (hecke_convolution G u complex_ring f1 f2)
              (\z. v(group_mul H gx (e(group_inv G z)))) (group_id G)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  SUBGOAL_THEN `!z:A. z IN group_carrier G ==> (e z:B) IN group_carrier H`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `hecke_convolution G u complex_ring f1
     (hecke_convolution G u complex_ring f2
       (\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))))
     (group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CONVOLUTION_EQ_RIGHT THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:B->complex)(group_mul H gx (e(group_inv G (x:A)))) =
      hecke_convolution G u complex_ring f2
       (\z. v(group_mul H (group_mul H gx (e(group_inv G x)))
                          (e(group_inv G z))))
       (group_id G)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MATCH_MP_TAC HECKE_ACTION_SLICE THEN ASM_REWRITE_TAC[]];
    AP_THM_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC_GEN THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MATCH_MP_TAC HECKE_ACTION_SLICE_LEFT_INVARIANT THEN ASM_REWRITE_TAC[]]);;

(* The indicator of a double coset acts as the sum of the right translates   *)
(* by a finite coset system, the indicator of u as the identity.             *)

let HECKE_ACTION_INDICATOR = prove
 (`!(G:A group) (H:B group) u (e:A->B) d (s:K->bool) reps (v:B->complex) gx.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        d IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u d s reps /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        gx IN group_carrier H
        ==> hecke_convolution G u complex_ring
              (hecke_indicator G u complex_ring d)
              (\z. v(group_mul H gx (e(group_inv G z)))) (group_id G) =
            vsum s (\i. v(group_mul H gx (e(reps i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`;
    `group_id G:A`] HECKE_CONVOLUTION_INDICATOR_LEFT) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HECKE_ACTION_SLICE_LEFT_INVARIANT THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`; `i:K`]
   HECKE_COSET_SYSTEM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV; GROUP_INV_INV]);;

let HECKE_ACTION_ID = prove
 (`!(G:A group) (H:B group) u (e:A->B) (v:B->complex) gx.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        gx IN group_carrier H
        ==> hecke_convolution G u complex_ring
              (hecke_indicator G u complex_ring (group_id G))
              (\z. v(group_mul H gx (e(group_inv G z)))) (group_id G) =
            v gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `complex_ring`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`;
    `group_id G:A`] HECKE_CONVOLUTION_LID_GEN) THEN
  ASM_REWRITE_TAC[GROUP_ID; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HECKE_ACTION_SLICE_LEFT_INVARIANT THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]);;

(* The action is additive and homogeneous in the Hecke function.             *)

let HECKE_CONVOLUTION_LADD_COMPLEX = prove
 (`!(G:A group) u (f1:A->complex) f2 f3.
        u subgroup_of G /\
        f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring
        ==> hecke_convolution G u complex_ring (\x. f1 x + f2 x) f3 =
            (\x. hecke_convolution G u complex_ring f1 f3 x +
                 hecke_convolution G u complex_ring f2 f3 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `complex_ring`; `f1:A->complex`;
    `f2:A->complex`; `f3:A->complex`] HECKE_CONVOLUTION_LADD_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let HECKE_CONVOLUTION_LMUL_COMPLEX = prove
 (`!(G:A group) u c (f1:A->complex) f2.
        u subgroup_of G /\ f1 IN hecke_functions G u complex_ring
        ==> hecke_convolution G u complex_ring (\x. c * f1 x) f2 =
            (\x. c * hecke_convolution G u complex_ring f1 f2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `complex_ring`; `c:complex`;
    `f1:A->complex`; `f2:A->complex`] HECKE_CONVOLUTION_LMUL_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let HECKE_FUNCTIONS_CMUL = prove
 (`!(G:A group) u c (f:A->complex).
        f IN hecke_functions G u complex_ring
        ==> (\x. c * f x) IN hecke_functions G u complex_ring`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `complex_ring`; `c:complex`; `f:A->complex`]
   HECKE_FUNCTIONS_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

(* For a Haar measure of G and u open and compact, the action is the         *)
(* integral of the right translates against the Hecke function, divided by   *)
(* the measure of u (from HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN, at the        *)
(* identity of G).                                                           *)

let HECKE_ACTION_HAAR_INTEGRAL = prove
 (`!(G:A group) (H:B group) top m u (e:A->B) f1 (v:B->complex) gx.
        haar_measure G top m /\ u subgroup_of G /\
        open_in top u /\ compact_in top u /\
        group_homomorphism (G,H) e /\
        f1 IN hecke_functions G u complex_ring /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        gx IN group_carrier H
        ==> measure_integral m (\x. v(group_mul H gx (e x)) * f1 x) =
            Cx(measure_value m u) *
            hecke_convolution G u complex_ring f1
              (\z. v(group_mul H gx (e(group_inv G z)))) (group_id G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
    `f1:A->complex`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`;
    `group_id G:A`] HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HECKE_ACTION_SLICE_LEFT_INVARIANT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
   [ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV; GROUP_INV_INV] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    UNDISCH_TAC `(f1:A->complex) IN hecke_functions G u complex_ring` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]]);;

(* A Hecke function with f * f = c1 f + c2 1 acts with the same relation.    *)

let HECKE_ACTION_QUADRATIC = prove
 (`!(G:A group) (H:B group) u (e:A->B) f1 c1 c2 (v:B->complex) w gx.
        group_homomorphism (G,H) e /\ u subgroup_of G /\
        f1 IN hecke_functions G u complex_ring /\
        hecke_indicator G u complex_ring (group_id G) IN
        hecke_functions G u complex_ring /\
        hecke_convolution G u complex_ring f1 f1 =
        (\x. c1 * f1 x +
             c2 * hecke_indicator G u complex_ring (group_id G) x) /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> v(group_mul H x (e y)) = v x) /\
        (!x. x IN group_carrier H
             ==> w x = hecke_convolution G u complex_ring f1
                         (\z. v(group_mul H x (e(group_inv G z))))
                         (group_id G)) /\
        gx IN group_carrier H
        ==> hecke_convolution G u complex_ring f1
              (\z. w(group_mul H gx (e(group_inv G z)))) (group_id G) =
            c1 * w gx + c2 * v gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `u:A->bool`; `e:A->B`; `f1:A->complex`;
    `f1:A->complex`; `v:B->complex`; `w:B->complex`; `gx:B`]
   HECKE_ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `\x:A. c1 * (f1:A->complex) x`;
    `\x:A. c2 * hecke_indicator G u complex_ring (group_id G) x`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`]
   HECKE_CONVOLUTION_LADD_COMPLEX) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `c1:complex`; `f1:A->complex`]
   HECKE_FUNCTIONS_CMUL) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `c2:complex`;
    `hecke_indicator G u complex_ring (group_id G:A)`]
   HECKE_FUNCTIONS_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `c1:complex`; `f1:A->complex`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`]
   HECKE_CONVOLUTION_LMUL_COMPLEX) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `c2:complex`;
    `hecke_indicator G u complex_ring (group_id G:A)`;
    `\z:A. (v:B->complex)(group_mul H gx (e(group_inv G z)))`]
   HECKE_CONVOLUTION_LMUL_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `u:A->bool`; `e:A->B`; `v:B->complex`; `gx:B`]
   HECKE_ACTION_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A double coset u d u with d^-1 = d is closed under inverses; so a         *)
(* function that is invariant under u on both sides has the same sum over a  *)
(* coset system and over its inverses, and the elements z * reps i and reps  *)
(* i^-1 * z lie in u for the same number of indices.                         *)
(* ------------------------------------------------------------------------- *)

let IN_DOUBLE_COSET_INV = prove
 (`!(G:A group) u d z.
        u subgroup_of G /\ d IN group_carrier G /\ group_inv G d = d /\
        z IN group_setmul G (right_coset G u d) u
        ==> group_inv G z IN group_setmul G (right_coset G u d) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`group_inv G (b:A)`; `group_inv G (a:A)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC]);;

let HECKE_COSET_SYSTEM_SUM_INV = prove
 (`!(G:A group) u d (s:K->bool) reps (ph:A->complex).
        u subgroup_of G /\ d IN group_carrier G /\ group_inv G d = d /\
        hecke_coset_system G u d s reps /\
        (!y i. y IN group_carrier G /\ i IN u
               ==> ph(group_mul G y i) = ph y /\
                   ph(group_mul G i y) = ph y)
        ==> vsum s (\i. ph(reps i)) =
            vsum s (\i. ph(group_inv G (reps i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:A. z IN group_setmul G (right_coset G u d) u
          ==> (ph:A->complex) z = ph d`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DOUBLE_COSET] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:K` o CONJUNCT1 o
    GEN_REWRITE_RULE I [hecke_coset_system]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `d:A`; `(reps:K->A) i`]
    IN_DOUBLE_COSET_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let HECKE_COSET_SYSTEM_INDICATOR_SUM_INV = prove
 (`!(G:A group) u d (s:K->bool) reps z.
        u subgroup_of G /\ d IN group_carrier G /\ group_inv G d = d /\
        FINITE s /\ hecke_coset_system G u d s reps /\
        z IN group_carrier G
        ==> vsum s (\i. if group_mul G z (reps i) IN u
                        then Cx(&1) else Cx(&0)) =
            vsum s (\i. if group_mul G (group_inv G (reps i)) z IN u
                        then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HECKE_COSET_SYSTEM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_indicator G u complex_ring (d:A) (group_inv G z) =
    hecke_indicator G u complex_ring d z`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_indicator] THEN AP_THM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `d:A`; `group_inv G (z:A)`]
        IN_DOUBLE_COSET_INV) THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      MATCH_MP_TAC IN_DOUBLE_COSET_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`; `z:A`]
   HECKE_COSET_SYSTEM_INDICATOR_SUM) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `group_inv G (z:A)`] HECKE_COSET_SYSTEM_INDICATOR_SUM) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(TRANS th1 (SYM th2)))) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `group_mul G z ((reps:K->A) i) =
      group_inv G (group_mul G (group_inv G (reps i)) (group_inv G z))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `group_mul G (group_inv G ((reps:K->A) i)) (group_inv G z) =
      group_inv G (group_mul G z (reps i))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL]; ASM_SIMP_TAC[]]]);;

(* An element z that normalizes u (z u = u z): conjugation by z keeps u,     *)
(* and x * z^-1 lies in u exactly when z^-1 * x does.                        *)

let NORMALIZER_CONJUGATE_IN_SUBGROUP = prove
 (`!(G:A group) u z x.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\ x IN u
        ==> group_mul G (group_inv G z) (group_mul G x z) IN u /\
            group_mul G (group_mul G z x) (group_inv G z) IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G x z:A`; `z:A`]
      IN_LEFT_COSET) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET; GROUP_MUL; GSYM GROUP_MUL_ASSOC;
                 GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID];
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G z x:A`; `z:A`]
      IN_RIGHT_COSET) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhand(concl th)))) THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC;
                 GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]]);;

let NORMALIZER_MUL_INV_IN_SUBGROUP = prove
 (`!(G:A group) u z x.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\ x IN group_carrier G
        ==> (group_mul G x (group_inv G z) IN u <=>
             group_mul G (group_inv G z) x IN u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`; `z:A`] IN_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`; `z:A`] IN_LEFT_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REFL_TAC);;

(* ========================================================================= *)
(* The completion at a nonzero prime u of a number field k as an instance of *)
(* the setting of FLT/localgl2iwahori.ml: r = the completed ring, a          *)
(* DVR; h = the embedding into its field of fractions; p = the irreducible   *)
(* element chosen in cbd_iwahori; the residue ring is finite with            *)
(* ideal_norm (ring_of_integers k) u elements; local_haar k u is a Haar      *)
(* measure of GL2 of the completed field.                                    *)
(* ========================================================================= *)

(* The terms of the place, for instantiating the theorems of                 *)
(* FLT/localgl2iwahori.ml.                                                   *)

let cbdreg3_place_terms =
 [`adic_completion_ring (ring_of_integers (k:A ring)) u`;
  `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
  `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers k) u) a}`;
  `@wq. ring_irreducible
          (adic_completion_ring (ring_of_integers (k:A ring)) u) wq`];;

let CBDREG3_PLACE_DATUM = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> DVR (adic_completion_ring (ring_of_integers k) u) /\
            field_of_fractions
              (adic_completion_ring (ring_of_integers k) u,
               fraction_ring(adic_completion_ring (ring_of_integers k) u))
              (ring_fractionate (adic_completion_ring (ring_of_integers k) u)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) u) a}) /\
            ring_irreducible (adic_completion_ring (ring_of_integers k) u)
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq) /\
            haar_measure
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) u))
                (adic_completion_field_topology (ring_of_integers k) u))
              (local_haar k u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN ASM_REWRITE_TAC[]);;

let CBDREG3_RESIDUE_CARD = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> FINITE(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers k) u)
              (ideal_generated (adic_completion_ring (ring_of_integers k) u)
                {(@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u)
                         wq)}))) /\
            CARD(ring_carrier(quotient_ring
              (adic_completion_ring (ring_of_integers k) u)
              (ideal_generated (adic_completion_ring (ring_of_integers k) u)
                {(@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u)
                         wq)}))) =
            ideal_norm (ring_of_integers k) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "dvr" (cbdreg3_conjunct "DVR" th) THEN
    LABEL_TAC "max" (cbdreg3_conjunct "maximal_ideal" th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "irr" o cbdreg3_conjunct "ring_irreducible") THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(LABEL_TAC "iso") THEN
  SUBGOAL_THEN
   `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) u)
      {(@wq. ring_irreducible
               (adic_completion_ring (ring_of_integers k) u) wq)} =
    ideal_generated (adic_completion_ring (ring_of_integers k) u)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u)`
  SUBST1_TAC THENL
   [REMOVE_THEN "max" MP_TAC THEN REMOVE_THEN "irr" MP_TAC THEN
    REMOVE_THEN "dvr" MP_TAC THEN
    REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN
    MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:A ring)) u))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[ideal_norm] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_RING_FINITENESS];
    MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN ASM_REWRITE_TAC[]]);;

(* The facts of the place as assumptions (the goal has number_field k,       *)
(* prime_ideal (ring_of_integers k) u and ~(u = {ring_0 k}) among its        *)
(* assumptions): DVR, field of fractions, the irreducible element, the Haar  *)
(* measure, the finite residue ring and its cardinality.                     *)

let CBDREG3_PLACE_TAC =
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_RESIDUE_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* The Iwahori group is a subgroup and the indicators of the double cosets   *)
(* of the Weyl element, of the normalizing element, of the identity and of   *)
(* diag(p^n,1) are Hecke functions (theorems of FLT/localgl2iwahori.ml       *)
(* at the place).                                                            *)

let CBDREG3_IWAHORI_HECKE = prove
 (`!(k:A ring) (u:A->bool) n.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> cbd_iwahori k u subgroup_of
            general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) u)) /\
            hecke_indicator
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (group_id
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))) IN
            hecke_functions
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring /\
            cbd_regular_iwahori k u n IN
            hecke_functions
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  REWRITE_TAC[cbd_iwahori; cbd_regular_iwahori] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL cbdreg3_place_terms GL2_IWAHORI_ELEMENTS) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL (cbdreg3_place_terms @ [`complex_ring`; `0`])
      GL2_IWAHORI_HECKE_INDICATOR_DIAG) THEN
    ASM_REWRITE_TAC[ring_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2];
    MP_TAC(ISPECL (cbdreg3_place_terms @ [`complex_ring`; `n:num`])
      GL2_IWAHORI_HECKE_INDICATOR_DIAG) THEN
    ASM_REWRITE_TAC[]]);;

(* Terms of the local group, of GL2 of the adeles, of the local topology and *)
(* of the embedding at u, for instantiating the general theorems.            *)

let cbdreg3_gu =
 `general_linear_group
   (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))
  :(reg3_lf^2^2)group`
and cbdreg3_ga =
 `general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`
and cbdreg3_top =
 `general_linear_topology
   (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))
   (adic_completion_field_topology (ring_of_integers k) u)
  :(reg3_lf^2^2)topology`
and cbdreg3_emb =
 `\x:reg3_lf^2^2.
     finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) u x):reg3_ad^2^2`;;

(* The Iwahori group has a nonzero Haar measure (it is open, compact and     *)
(* not empty: REG_PLACE_IWAHORI).                                            *)

let CBDREG3_IWAHORI_VOLUME = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> ~(Cx(measure_value (local_haar k u) (cbd_iwahori k u)) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] REG_PLACE_IWAHORI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[CX_INJ] THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_top; `local_haar (k:A ring) u`;
    `cbd_iwahori (k:A ring) u`] HAAR_MEASURE_OPEN_POS) THEN
  MP_TAC(ISPECL [cbdreg3_gu; cbdreg3_top; `local_haar (k:A ring) u`]
    HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  DISCH_THEN(MP_TAC o SPEC `cbd_iwahori (k:A ring) u` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN SET_TAC[]);;

(* THE BRIDGE at the place: for a function v on GL2 of the adeles that is    *)
(* right invariant under the embedded Iwahori group, the integral of the     *)
(* right translates at u against a Hecke function, divided by the volume of  *)
(* the Iwahori group, is the action of the Hecke function.                   *)

let CBDREG3_OP_ACTION = prove
 (`!(k:A ring) (u:A->bool) f1 (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        f1 IN hecke_functions
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
               (cbd_iwahori k u) complex_ring /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> inv(Cx(measure_value (local_haar k u) (cbd_iwahori k u))) *
            measure_integral (local_haar k u)
              (\x. v(ring_matrix_mul (adele_ring k) gx
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u x))) *
                   f1 x) =
            hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring f1
              (\z. v(ring_matrix_mul (adele_ring k) gx
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u
                          (group_inv
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) u))) z)))))
              (group_id
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] REG_PLACE_IWAHORI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_IWAHORI_VOLUME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; cbdreg3_top; `local_haar (k:A ring) u`;
    `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    `f1:reg3_lf^2^2->complex`; `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   HECKE_ACTION_HAAR_INTEGRAL) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* The operators cbd_iwahori_s k u and cbd_iwahori_om k u on a function that *)
(* is right invariant under the embedded Iwahori group at u: they are the    *)
(* actions of the indicators of the double cosets of the Weyl element and of *)
(* the normalizing element.                                                  *)
(* ========================================================================= *)

let CBDREG3_S_ACTION = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_iwahori_s k u v gx =
            hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (hecke_indicator
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u) complex_ring
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))))
              (\z. v(ring_matrix_mul (adele_ring k) gx
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u
                          (group_inv
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) u))) z)))))
              (group_id
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_iwahori_s] THEN
  MATCH_MP_TAC CBDREG3_OP_ACTION THEN ASM_REWRITE_TAC[] THEN
  CBDREG3_PLACE_TAC THEN REWRITE_TAC[cbd_iwahori] THEN
  MP_TAC(ISPECL (cbdreg3_place_terms @ [`complex_ring`])
    GL2_IWAHORI_HECKE_INDICATOR_WEYL) THEN
  ASM_REWRITE_TAC[]);;

let CBDREG3_OM_ACTION = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_iwahori_om k u v gx =
            hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (hecke_indicator
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u) complex_ring
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) u)
                    {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) u) a}
                    (@wq. ring_irreducible
                            (adic_completion_ring (ring_of_integers k) u)
                            wq))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))))
              (\z. v(ring_matrix_mul (adele_ring k) gx
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u
                          (group_inv
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) u))) z)))))
              (group_id
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_iwahori_om] THEN
  MATCH_MP_TAC CBDREG3_OP_ACTION THEN ASM_REWRITE_TAC[] THEN
  CBDREG3_PLACE_TAC THEN REWRITE_TAC[cbd_iwahori] THEN
  MP_TAC(ISPECL (cbdreg3_place_terms @ [`complex_ring`])
    GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Members of a class space of a level that is Iwahori at u, and the data of *)
(* the two operators at u: coset systems, translates.                        *)
(* ========================================================================= *)

(* A member is a continuous member of the L2 space that vanishes off GL2 of  *)
(* the adeles and is right invariant under the level, hence under the        *)
(* embedded Iwahori group at u (GPS_CLASS_MEMBER).                           *)

let CBDREG3_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc lev s chis tb u (v:reg3_ad^2^2->complex).
        v IN cbd_class_space k s0 xc lev s chis tb /\
        cbd_iwahori_at k u lev
        ==> v IN cbd_cont_members k s0 xc /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) v /\
            (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
                 ==> v gx = Cx(&0)) /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN cbd_iwahori k u
                   ==> v(ring_matrix_mul (adele_ring k) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u y))) =
                       v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GPS_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[cbd_cont_members; IN_ELIM_THM; cont_member_submodule] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_lf^2^2`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `lev:reg3_ad^2^2->bool`)) (concl th) &&
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  ASM_REWRITE_TAC[]);;

(* The Weyl element: it lies in GL2 of the completed field and is its own    *)
(* inverse.                                                                  *)

let CBDREG3_WEYL_ELEMENT = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))) IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u))) /\
            group_inv (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) u)))
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))) =
            (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  MP_TAC(ISPECL cbdreg3_place_terms GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_LINV_EQ] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
    `ring_1(fraction_ring
       (adic_completion_ring (ring_of_integers (k:A ring)) u))`]
   GL2_IWAHORI_NORMALIZER_MUL) THEN
  SIMP_TAC[RING_1]);;

(* The Weyl element and the normalizing element as terms.                    *)

let cbdreg3_w = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (ring_mat2
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_1(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_1(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u))))`)
and cbdreg3_om = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (ring_mat2
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_1(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_fractionate
         (adic_completion_ring (ring_of_integers k) u)
         {a | ring_regular
                (adic_completion_ring (ring_of_integers k) u) a}
         (@wq. ring_irreducible
                 (adic_completion_ring (ring_of_integers k) u) wq))
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u))))`);;

(* The operator cbd_iwahori_s on a right invariant function is the sum of    *)
(* the right translates by any finite coset system of the double coset of    *)
(* the Weyl element.                                                         *)

let CBDREG3_S_SUM = prove
 (`!(k:A ring) (u:A->bool) (c:K->bool) (rs:K->reg3_lf^2^2)
    (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        FINITE c /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
          (ring_mat2
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u))))
          c rs /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_iwahori_s k u v gx =
            vsum c
             (\b. v(ring_matrix_mul (adele_ring k) gx
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u (rs b)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   CBDREG3_S_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_w; `c:K->bool`; `rs:K->reg3_lf^2^2`;
    `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] HECKE_ACTION_INDICATOR) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL]);;

(* A residue system c of the completed ring modulo its irreducible element   *)
(* gives a coset system of the double coset of the Weyl element with         *)
(* ideal_norm (ring_of_integers k) u integral members.                       *)

let CBDREG3_S_DATA = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> ?(c:(num->A->bool)->bool) (rs:(num->A->bool)->reg3_lf^2^2).
          FINITE c /\ CARD c = ideal_norm (ring_of_integers k) u /\
          hecke_coset_system
            (general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
            (cbd_iwahori k u)
            (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u))))
            c rs /\
          (!b. b IN c ==> rs b IN local_integral_set k u) /\
          (!(v:reg3_ad^2^2->complex) gx.
             (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN cbd_iwahori k u
                    ==> v(ring_matrix_mul (adele_ring k) x
                          (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) u y))) =
                        v x) /\
             gx IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_iwahori_s k u v gx =
                 vsum c
                  (\b. v(ring_matrix_mul (adele_ring k) gx
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u (rs b))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) u`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) u)
       {(@wq. ring_irreducible
                (adic_completion_ring (ring_of_integers k) u) wq)}`]
   RING_RESIDUE_SYSTEM_EXISTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uc")
      ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `FINITE(c:(num->A->bool)->bool) /\
    CARD c = ideal_norm (ring_of_integers (k:A ring)) u`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL (cbdreg3_place_terms @ [`c:(num->A->bool)->bool`])
     GL2_IWAHORI_WEYL_HECKE_COSET_SYSTEM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `c:(num->A->bool)->bool` THEN
  EXISTS_TAC
   `\b:num->A->bool.
       ring_mat2
        ((ring_fractionate
           (adic_completion_ring (ring_of_integers k) u)
           {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) u) a}) b)
        (ring_1 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
        (ring_1 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
        (ring_0 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
     :reg3_lf^2^2` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mat2 (b:num->A->bool)
        (ring_1 (adic_completion_ring (ring_of_integers k) u))
        (ring_1 (adic_completion_ring (ring_of_integers k) u))
        (ring_0 (adic_completion_ring (ring_of_integers k) u))
      :(num->A->bool)^2^2` THEN
    SUBGOAL_THEN
     `(b:num->A->bool) IN
      ring_carrier
       (adic_completion_ring (ring_of_integers k) u)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL cbdreg3_place_terms GL2_IWAHORI_MATRIX_MAP) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID;
                   RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDREG3_S_SUM THEN
    ASM_REWRITE_TAC[]]);;

(* The normalizing element: it lies in GL2 of the completed field and        *)
(* normalizes the Iwahori group; cbd_iwahori_om is the right translation by  *)
(* its embedding.                                                            *)

let CBDREG3_OM_ELEMENT = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_fractionate
                (adic_completion_ring (ring_of_integers k) u)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) u) a}
                (@wq. ring_irreducible
                        (adic_completion_ring (ring_of_integers k) u) wq))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))) IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u))) /\
            left_coset
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u)
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u) wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))))
              (cbd_iwahori k u) =
            right_coset
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u)
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u)
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u) wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL cbdreg3_place_terms GL2_IWAHORI_NORMALIZER)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDREG3_OM_TRANSLATE = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_iwahori_om k u v gx =
            v(ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) u)
                    {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) u) a}
                    (@wq. ring_irreducible
                            (adic_completion_ring (ring_of_integers k) u) wq))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   CBDREG3_OM_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_om]
    HECKE_COSET_SYSTEM_NORMALIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_om; mk_setenum([cbdreg3_om],type_of cbdreg3_om);
    `\i:reg3_lf^2^2. i`;
    `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] HECKE_ACTION_INDICATOR) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL; FINITE_SING;
    VSUM_SING]);;

(* ========================================================================= *)
(* The indicators of the double cosets of the Weyl element and of the        *)
(* normalizing element as Hecke functions, and the quadratic relation of the *)
(* first with q = ideal_norm (ring_of_integers k) u (theorems of             *)
(* FLT/localgl2iwahori.ml at the place, with complex coefficients).          *)
(* ========================================================================= *)

let cbdreg3_ew = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (hecke_indicator
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
       (cbd_iwahori k u) complex_ring
       (ring_mat2
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
         (ring_1(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
         (ring_1(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))))`)
and cbdreg3_eom = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (hecke_indicator
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
       (cbd_iwahori k u) complex_ring
       (ring_mat2
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
         (ring_1(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
         (ring_fractionate
           (adic_completion_ring (ring_of_integers k) u)
           {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) u) a}
           (@wq. ring_irreducible
                   (adic_completion_ring (ring_of_integers k) u) wq))
         (ring_0(fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))))`)
and cbdreg3_eid = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (hecke_indicator
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
       (cbd_iwahori k u) complex_ring
       (group_id
         (general_linear_group
           (fraction_ring
             (adic_completion_ring (ring_of_integers k) u)))))`);;

let CBDREG3_WEYL_HECKE = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> (hecke_indicator
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))))) IN
            hecke_functions
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring /\
            (hecke_indicator
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u)
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u) wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))))) IN
            hecke_functions
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring /\
            hecke_convolution
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (hecke_indicator
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u) complex_ring
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))))
              (hecke_indicator
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u) complex_ring
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))))) =
            (\x. Cx(&(ideal_norm (ring_of_integers k) u) - &1) *
                 (hecke_indicator
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                   (cbd_iwahori k u) complex_ring
                   (ring_mat2
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) u))))) x +
                 Cx(&(ideal_norm (ring_of_integers k) u)) *
                 (hecke_indicator
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                   (cbd_iwahori k u) complex_ring
                   (group_id
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) u))))) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL (cbdreg3_place_terms @ [`complex_ring`])
     GL2_IWAHORI_HECKE_INDICATOR_WEYL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
     (ISPECL (cbdreg3_place_terms @ [`complex_ring`])
       GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE
   [GSYM cbd_iwahori; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM]
   (ISPECL (cbdreg3_place_terms @ [`complex_ring`])
     GL2_IWAHORI_HECKE_INDICATOR_WEYL_MUL_SELF)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `&(ideal_norm (ring_of_integers (k:A ring)) u - 1) =
    &(ideal_norm (ring_of_integers k) u) - &1`
   (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
  MATCH_MP_TAC IDEAL_NORM_POS THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

(* ========================================================================= *)
(* The two operators keep right invariance under the embedded Iwahori group  *)
(* (HECKE_ACTION_RIGHT_INVARIANT), and S S = (q - 1) S + q                   *)
(* (HECKE_ACTION_QUADRATIC with the quadratic relation of                    *)
(* FLT/localgl2iwahori.ml).                                                  *)
(* ========================================================================= *)

let CBDREG3_S_RINV = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN cbd_iwahori k u
                   ==> (cbd_iwahori_s k u v)(ring_matrix_mul (adele_ring k) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u y))) =
                       (cbd_iwahori_s k u v) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_lf^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (y:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (x:reg3_ad^2^2)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u (y:reg3_lf^2^2)))`]
   CBDREG3_S_ACTION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`; `x:reg3_ad^2^2`]
   CBDREG3_S_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_ew; `v:reg3_ad^2^2->complex`; `x:reg3_ad^2^2`;
    `y:reg3_lf^2^2`] HECKE_ACTION_RIGHT_INVARIANT) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL]);;

let CBDREG3_OM_RINV = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN cbd_iwahori k u
                   ==> (cbd_iwahori_om k u v)(ring_matrix_mul (adele_ring k) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u y))) =
                       (cbd_iwahori_om k u v) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_lf^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (y:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (x:reg3_ad^2^2)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u (y:reg3_lf^2^2)))`]
   CBDREG3_OM_ACTION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`; `x:reg3_ad^2^2`]
   CBDREG3_OM_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_eom; `v:reg3_ad^2^2->complex`; `x:reg3_ad^2^2`;
    `y:reg3_lf^2^2`] HECKE_ACTION_RIGHT_INVARIANT) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL]);;

let CBDREG3_S_SQUARE = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
             ==> v gx = Cx(&0))
        ==> cbd_iwahori_s k u (cbd_iwahori_s k u v) =
            (\gx. Cx(&(ideal_norm (ring_of_integers k) u) - &1) *
                 cbd_iwahori_s k u v gx +
                 Cx(&(ideal_norm (ring_of_integers k) u)) * v gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC;
    ASM_SIMP_TAC[cbd_iwahori_s; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`]
    CBDREG3_S_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `cbd_iwahori_s (k:A ring) u v`;
    `gx:reg3_ad^2^2`] CBDREG3_S_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_ew;
    `Cx(&(ideal_norm (ring_of_integers (k:A ring)) u) - &1)`;
    `Cx(&(ideal_norm (ring_of_integers (k:A ring)) u))`;
    `v:reg3_ad^2^2->complex`; `cbd_iwahori_s (k:A ring) u v`;
    `gx:reg3_ad^2^2`] HECKE_ACTION_QUADRATIC) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDREG3_S_ACTION THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The two operators are linear on the functions that are right invariant    *)
(* under the embedded Iwahori group at u (clause (b)).                       *)
(* ========================================================================= *)

let CBDREG3_S_LINEAR = prove
 (`!(k:A ring) (u:A->bool) (v1:reg3_ad^2^2->complex) v2 c1 c2.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v1(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v1 x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v2(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v2 x)
        ==> cbd_iwahori_s k u (\gx. c1 * v1 gx + c2 * v2 gx) =
            (\gx. c1 * cbd_iwahori_s k u v1 gx +
                 c2 * cbd_iwahori_s k u v2 gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_iwahori_s; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs:(num->A->bool)->reg3_lf^2^2` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(ISPECL
     [`\gx:reg3_ad^2^2. c1 * (v1:reg3_ad^2^2->complex) gx + c2 * v2 gx`;
      `gx:reg3_ad^2^2`] th) THEN
    MP_TAC(ISPECL [`v1:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] th) THEN
    MP_TAC(ISPECL [`v2:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL]);;

let CBDREG3_OM_LINEAR = prove
 (`!(k:A ring) (u:A->bool) (v1:reg3_ad^2^2->complex) v2 c1 c2.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v1(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v1 x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v2(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v2 x)
        ==> cbd_iwahori_om k u (\gx. c1 * v1 gx + c2 * v2 gx) =
            (\gx. c1 * cbd_iwahori_om k u v1 gx +
                 c2 * cbd_iwahori_om k u v2 gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_iwahori_om; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`;
    `\gx:reg3_ad^2^2. c1 * (v1:reg3_ad^2^2->complex) gx + c2 * v2 gx`;
    `gx:reg3_ad^2^2`] CBDREG3_OM_TRANSLATE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v1:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   CBDREG3_OM_TRANSLATE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v2:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ========================================================================= *)
(* Levels that are Iwahori at u. An element x of the level is the product    *)
(* of the embedding of its component at u, which lies in the Iwahori group,  *)
(* and an element of the level that commutes with everything embedded at u.  *)
(* ========================================================================= *)

let cbdreg3_ga_mul = ISPEC `adele_ring (k:A ring)` STA_GL_MUL;;

let CBDREG3_GROUP_SPLIT = GROUP_RULE
 `!G (a:A) x.
        a IN group_carrier G /\ x IN group_carrier G
        ==> x = group_mul G a (group_mul G (group_inv G a) x)`;;

let CBDREG3_LEVEL_SPLIT = prove
 (`!(k:A ring) s lev (u:A->bool) (x:reg3_ad^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        cbd_level k s lev /\ cbd_iwahori_at k u lev /\ x IN lev
        ==> ?xu x'.
              xu IN cbd_iwahori k u /\ x' IN lev /\
              x = ring_matrix_mul (adele_ring k)
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) u xu)) x' /\
              (!z. z IN group_carrier(general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                   ==> ring_matrix_mul (adele_ring k) x'
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u z)) =
                       ring_matrix_mul (adele_ring k)
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u z)) x')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP STF_LEVEL_FACTS th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "em")) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `local_at (k:A ring) u (x:reg3_ad^2^2) IN cbd_iwahori k u`
  ASSUME_TAC THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `a:reg3_ad^2^2 =
    finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) u
       (local_at k u (x:reg3_ad^2^2)))` THEN
  SUBGOAL_THEN `(a:reg3_ad^2^2) IN lev` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN USE_THEN "em" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    (x:reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    local_at (k:A ring) u (x:reg3_ad^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subgroup_of]; ALL_TAC] THEN
  ABBREV_TAC
   `x':reg3_ad^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (group_inv (general_linear_group(adele_ring k)) a) x` THEN
  SUBGOAL_THEN `(x':reg3_ad^2^2) IN lev` ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`;
      `lev:reg3_ad^2^2->bool`;
      `group_inv (general_linear_group(adele_ring k)) (a:reg3_ad^2^2)`;
      `x:reg3_ad^2^2`] IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV; cbdreg3_ga_mul];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_at (k:A ring) u (x':reg3_ad^2^2) =
    group_id (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] STA_LOCAL_AT_HOM) THEN
    ASM_REWRITE_TAC[group_homomorphism; cbdreg3_ga_mul] THEN STRIP_TAC THEN
    CBDREG3_UNABBREV_TAC "x'" THEN ASM_SIMP_TAC[GROUP_INV] THEN
    CBDREG3_UNABBREV_TAC "a" THEN
    ASM_SIMP_TAC[STF_LOCAL_AT_EMBED; RING_OF_INTEGERS; GROUP_MUL_LINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`local_at (k:A ring) u (x:reg3_ad^2^2)`; `x':reg3_ad^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "x'" THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`;
      `a:reg3_ad^2^2`; `x:reg3_ad^2^2`] CBDREG3_GROUP_SPLIT) THEN
    ASM_REWRITE_TAC[cbdreg3_ga_mul];
    X_GEN_TAC `z:reg3_lf^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x':reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `u:A->bool`; `x':reg3_ad^2^2`; `z:reg3_lf^2^2`]
     STA_EMBED_CONJ) THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]]);;

(* An element embedded at a prime u of the bad set s lies in the finite      *)
(* adelic group and is integral (trivial) at the primes outside s.           *)

let CBDREG3_EMBED_OUTSIDE = prove
 (`!(k:A ring) (u:A->bool) s (z:reg3_lf^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        u IN s /\
        z IN group_carrier(general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
        ==> (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) u z)) IN
            finite_adelic_gl_subgroup k /\
            (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~(p IN s)
                 ==> local_at k p
                       (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u z)) IN
                     local_integral_set k p)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ASM_SIMP_TAC[STA_EMBED_LOCAL_AT] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_LOCAL_INTEGRAL_SET_ID) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS]]);;

(* A level contains a level, for the same bad set, whose conjugates by       *)
(* finitely many given elements (integral outside the bad set) lie in it     *)
(* (induction with GPS_LEVEL_CONJUGATE).                                     *)

let CBDREG3_LEVEL_COMMON = prove
 (`!(k:A ring) s lev (t:reg3_ad^2^2->bool).
        number_field k /\ cbd_level k s lev /\ FINITE t /\
        (!a. a IN t
             ==> a IN finite_adelic_gl_subgroup k /\
                 (!p. prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\ ~(p IN s)
                      ==> local_at k p a IN local_integral_set k p))
        ==> ?lev'. cbd_level k s lev' /\ lev' SUBSET lev /\
                   (!a x. a IN t /\ x IN lev'
                          ==> ring_matrix_mul (adele_ring k)
                                (ring_matrix_mul (adele_ring k)
                                  (group_inv
                                    (general_linear_group(adele_ring k)) a) x)
                                a IN lev)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`t:reg3_ad^2^2->bool`,`t:reg3_ad^2^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `lev:reg3_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET_REFL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a0:reg3_ad^2^2`; `t:reg3_ad^2^2->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> MP_TAC(MP ih th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `lev1:reg3_ad^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev1:reg3_ad^2^2->bool`;
    `a0:reg3_ad^2^2`] GPS_LEVEL_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A finite sum of members of a class space is a member (induction with      *)
(* GPS_CLASS_SUBSPACE).                                                      *)

let CBDREG3_CLASS_VSUM = prove
 (`!(k:A ring) s0 xc s lev tb (t:K->bool) (f:K->reg3_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
        FINITE t /\
        (!i. i IN t
             ==> f i IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
        ==> (\gx. vsum t (\i. f i gx)) IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(SPEC_ALL GPS_CLASS_SUBSPACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add" o CONJUNCT1)) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (CONJUNCT2 VSUM_CLAUSES) th]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "add" MATCH_MP_TAC THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A member of the class space of a level lev' that is right invariant       *)
(* under another level lev with the same bad set is a member of the class    *)
(* space of lev: of the clauses of isotypic_cusp_form_at only the            *)
(* invariance under the level and the Hecke clause mention the level; the    *)
(* system of GPS_COSET_SYSTEM serves both levels, and the coset sum does     *)
(* not depend on the system (HECKE_COSET_SYSTEM_SUM_EQ).                     *)

let CBDREG3_CLASS_GROW = prove
 (`!(k:A ring) s0 xc lev s lev' chis tb (f:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ cbd_level k s lev' /\
        f IN cbd_class_space k s0 xc lev' s chis tb /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> f(ring_matrix_mul (adele_ring k) x y) = f x)
        ==> f IN cbd_class_space k s0 xc lev s chis tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s lev'`) THEN
  REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    try is_exists(rand(snd(dest_forall(concl th))))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps0:num->reg3_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps1:num->reg3_ad^2^2`
   (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`] th) THEN
    MP_TAC(SPECL [`s:(A->bool)->bool`; `lev':reg3_ad^2^2->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `reps1:num->reg3_ad^2^2` THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[hecke_coset_system]); ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
      lev' (hecke_generator k P)
      (0..ideal_norm (ring_of_integers k) P)
      (reps0:num->reg3_ad^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_coset_system] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`;
    `lev':reg3_ad^2^2->bool`; `hecke_generator (k:A ring) P`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    `reps0:num->reg3_ad^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    `reps1:num->reg3_ad^2^2`; `f:reg3_ad^2^2->complex`; `y:reg3_ad^2^2`]
    HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[HECKE_GENERATOR];
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Clause (a): the two operators map a class space of a level that is        *)
(* Iwahori at u to itself.                                                   *)
(* ========================================================================= *)

(* A prime of the bad set of a level is a nonzero prime.                     *)

let CBDREG3_LEVEL_PRIME = prove
 (`!(k:A ring) s lev (u:A->bool).
        cbd_level k s lev /\ u IN s
        ==> prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o el 4 o CONJUNCTS) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[]);;

(* The embedding at u is multiplicative and commutes with inverses.          *)

let CBDREG3_EMBED_CLAUSES = prove
 (`!(k:A ring) (u:A->bool).
        (!x:reg3_lf^2^2.
            x IN group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))
            ==> (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) u x)) IN
                group_carrier(general_linear_group(adele_ring k)) /\
                finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   (group_inv
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) u))) x)) =
                group_inv (general_linear_group(adele_ring k))
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) u x))) /\
        (!(x:reg3_lf^2^2) y.
            x IN group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))) /\
            y IN group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))
            ==> finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   (group_mul
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u))) x y)) =
                ring_matrix_mul (adele_ring k)
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) u x))
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) u y)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; cbdreg3_ga_mul; SUBSET;
              FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* Conjugation by the embedding of an element z that normalizes the Iwahori  *)
(* group keeps the level.                                                    *)

let CBDREG3_CONJ_SPLIT = prove
 (`!G (a:A) b x.
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN group_carrier G /\ group_mul G x a = group_mul G a x
        ==> group_mul G (group_mul G (group_inv G a) (group_mul G b x)) a =
            group_mul G (group_mul G (group_inv G a) (group_mul G b a)) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]);;

let CBDREG3_LEVEL_NORMALIZER = prove
 (`!(k:A ring) s lev (u:A->bool) (z:reg3_lf^2^2) (x:reg3_ad^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        z IN group_carrier(general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u))) /\
        left_coset
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u))) z
          (cbd_iwahori k u) =
        right_coset
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u) z /\
        x IN lev
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring k))
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) u z))) x)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) u z)) IN lev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`;
    `x:reg3_ad^2^2`] CBDREG3_LEVEL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xu:reg3_lf^2^2`
   (X_CHOOSE_THEN `x1:reg3_ad^2^2` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP STF_LEVEL_FACTS th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(LABEL_TAC "em" o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(xu:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  SUBGOAL_THEN
   `(x1:reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u (z:reg3_lf^2^2)))`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u (xu:reg3_lf^2^2)))`;
    `x1:reg3_ad^2^2`] CBDREG3_CONJ_SPLIT) THEN
  ASM_SIMP_TAC[cbdreg3_ga_mul] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(reg3_ad^2^2)group`;
    `lev:reg3_ad^2^2->bool`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (group_inv (general_linear_group(adele_ring k))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u (z:reg3_lf^2^2))))
       (ring_matrix_mul (adele_ring k)
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u (xu:reg3_lf^2^2)))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u (z:reg3_lf^2^2))))`;
    `x1:reg3_ad^2^2`] IN_SUBGROUP_MUL) THEN
  ASM_REWRITE_TAC[cbdreg3_ga_mul] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; `z:reg3_lf^2^2`;
    `xu:reg3_lf^2^2`] NORMALIZER_CONJUGATE_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> USE_THEN "em" (MP_TAC o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The variables of a class space, with their types.                         *)

let cbdreg3_cs_vars =
  snd(strip_comb
   `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb`);;

(* cbd_iwahori_om is the cut-off right translation by the embedded           *)
(* normalizing element; it maps the class space to itself                    *)
(* (STF_TRANSLATE_SHRINK at the same level).                                 *)

let CBDREG3_OM_FUN = prove
 (`!(k:A ring) (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> cbd_iwahori_om k u v =
            (\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
                  then v(ring_matrix_mul (adele_ring k) gx
                          (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) u
              (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u)
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u) wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))))))
                  else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC CBDREG3_OM_TRANSLATE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[cbd_iwahori_om]]);;

let CBDREG3_OM_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc lev s tb (u:A->bool)
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> cbd_iwahori_om k u v IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`]
    CBDREG3_OM_FUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `s:(A->bool)->bool`; cbdreg3_om]
   CBDREG3_EMBED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 5 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars;
    `v:reg3_ad^2^2->complex`;
    mk_comb(cbdreg3_emb,cbdreg3_om);
    el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars]
   STF_TRANSLATE_SHRINK) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDREG3_LEVEL_NORMALIZER THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]);;

(* cbd_iwahori_s of a function that is right invariant under the level is    *)
(* right invariant under the level: split the element of the level           *)
(* (CBDREG3_LEVEL_SPLIT) and move its part away from u past the embedded     *)
(* representatives.                                                          *)

let CBDREG3_S_LEVEL_INVARIANT = prove
 (`!(k:A ring) s lev (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x)
        ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN lev
                  ==> cbd_iwahori_s k u v
                        (ring_matrix_mul (adele_ring k) x y) =
                      cbd_iwahori_s k u v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN cbd_iwahori k u
           ==> (v:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u y))) =
               (v:reg3_ad^2^2->complex) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`]
    CBDREG3_S_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sinv") THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs:(num->A->bool)->reg3_lf^2^2` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_ad^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`;
    `y:reg3_ad^2^2`] CBDREG3_LEVEL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yu:reg3_lf^2^2`
   (X_CHOOSE_THEN `y1:reg3_ad^2^2` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP STF_LEVEL_FACTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(yu:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u))) /\
    (y1:reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "e1" o CONJUNCT1) THEN
  ABBREV_TAC
   `x1:reg3_ad^2^2 =
    ring_matrix_mul (adele_ring (k:A ring)) x
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (yu:reg3_lf^2^2)))` THEN
  SUBGOAL_THEN
   `(x1:reg3_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x1" THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) x
      (ring_matrix_mul (adele_ring k)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (yu:reg3_lf^2^2)))
        (y1:reg3_ad^2^2)) =
    ring_matrix_mul (adele_ring k) (x1:reg3_ad^2^2) y1`
  SUBST1_TAC THENL
   [EXPAND_TAC "x1" THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x1:reg3_ad^2^2)
        (y1:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `cbd_iwahori_s (k:A ring) u v x1` THEN CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "x1" THEN USE_THEN "sinv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(ISPECL
     [`v:reg3_ad^2^2->complex`;
      `ring_matrix_mul (adele_ring (k:A ring)) (x1:reg3_ad^2^2)
        (y1:reg3_ad^2^2)`] th) THEN
    MP_TAC(ISPECL [`v:reg3_ad^2^2->complex`; `x1:reg3_ad^2^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(rs:(num->A->bool)->reg3_lf^2^2) b IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] STF_LOCAL_INTEGRAL_SET_ID) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (x1:reg3_ad^2^2)
        (y1:reg3_ad^2^2))
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u
          ((rs:(num->A->bool)->reg3_lf^2^2) b))) =
    ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k) x1
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (rs b)))) y1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GENERAL_LINEAR_GROUP_MUL_ASSOC]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `lev:reg3_ad^2^2->bool`)) (concl th) &&
    is_forall(concl th))) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]);;

(* cbd_iwahori_s maps the class space to itself: it is the sum of the        *)
(* cut-off right translates by the embedded representatives; these are       *)
(* members at a smaller level lev1 (CBDREG3_LEVEL_COMMON,                    *)
(* STF_TRANSLATE_SHRINK), so is their sum (CBDREG3_CLASS_VSUM), and the sum  *)
(* is right invariant under the level (CBDREG3_CLASS_GROW).                  *)

let CBDREG3_S_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc lev s tb (u:A->bool)
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> cbd_iwahori_s k u v IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDREG3_CLASS_GROW THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs:(num->A->bool)->reg3_lf^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!b. b IN c
        ==> (rs:(num->A->bool)->reg3_lf^2^2) b IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] STF_LOCAL_INTEGRAL_SET_ID) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`;
    `IMAGE (\b:num->A->bool.
              finite_gl_embedding (k:A ring)
               (local_gl_embedding (ring_of_integers k) u
                 ((rs:(num->A->bool)->reg3_lf^2^2) b)):reg3_ad^2^2) c`]
   CBDREG3_LEVEL_COMMON) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDREG3_EMBED_OUTSIDE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lev1:reg3_ad^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "conj")))) THEN
  EXISTS_TAC `lev1:reg3_ad^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CBDREG3_S_LEVEL_INVARIANT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `cbd_iwahori_s (k:A ring) u (v:reg3_ad^2^2->complex) =
    (\gx. vsum c
       (\b. (\b gx.
               if gx IN group_carrier(general_linear_group(adele_ring k))
               then v(ring_matrix_mul (adele_ring k) gx
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) u
                          ((rs:(num->A->bool)->reg3_lf^2^2) b))))
               else Cx(&0)) b gx))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:reg3_ad^2^2` THEN
    ASM_CASES_TAC
     `(gx:reg3_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[cbd_iwahori_s; GSYM COMPLEX_VEC_0; VSUM_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDREG3_CLASS_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 5 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars;
    `v:reg3_ad^2^2->complex`;
    `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) u
        ((rs:(num->A->bool)->reg3_lf^2^2) b)):reg3_ad^2^2`;
    `lev1:reg3_ad^2^2->bool`; el 4 cbdreg3_cs_vars]
   STF_TRANSLATE_SHRINK) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `s:(A->bool)->bool`;
    `(rs:(num->A->bool)->reg3_lf^2^2) b`] CBDREG3_EMBED_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
  USE_THEN "conj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `b:num->A->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The central character at u: the embedding at u of a scalar matrix t is    *)
(* the scalar matrix of the local idele of t; members of the class space     *)
(* transform under the scalar matrices of the unit ideles by the character.  *)
(* Hence a character with a nonzero member at a level that is Iwahori at u   *)
(* is unramified at u (REG_IWAHORI_CHARACTER_UNRAMIFIED).                    *)
(* ========================================================================= *)

let CBDREG3_EMBED_SCALAR = prove
 (`!(k:A ring) (u:A->bool) (t:reg3_lf).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           (ring_mat2 t
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
             t)) =
        ring_matrix_scalar (adele_ring k)
         (ring_1(infinite_adele_ring k),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = u then t
                else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) Q))))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; finite_gl_embedding;
           local_gl_embedding; ring_matrix_scalar; ring_mat2; LAMBDA_BETA;
           ARITH] THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
              finite_adele_splice; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

(* Members transform under the scalar matrices of the unit ideles by the     *)
(* character.                                                                *)

let CBDREG3_MEMBER_CENTRAL = prove
 (`!(k:A ring) s0 xc (v:reg3_ad^2^2->complex).
        v IN cbd_cont_members k s0 xc
        ==> !a gx. ring_unit (adele_ring k) a /\
                   gx IN group_carrier(general_linear_group(adele_ring k))
                   ==> v(ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) a) gx) =
                       xc a * v gx`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cont_members; IN_ELIM_THM; cont_member_submodule;
              member_submodule; automorphic_function] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The scalar matrix of a unit of the completed ring lies in the Iwahori     *)
(* group.                                                                    *)

let CBDREG3_SCALAR_UNIT_IWAHORI = prove
 (`!(k:A ring) (u:A->bool) (t:reg3_lf).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        t IN higher_units_at (ring_of_integers k) u 0
        ==> ring_mat2 t
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
             t IN cbd_iwahori k u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  CBDREG3_PLACE_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP; IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[cbd_iwahori] THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_place_terms; el 2 cbdreg3_place_terms;
    el 3 cbdreg3_place_terms;
    `ring_mat2
      ((ring_fractionate
         (adic_completion_ring (ring_of_integers k) u)
         {a | ring_regular
                (adic_completion_ring (ring_of_integers k) u) a})
        (a:num->A->bool))
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      ((ring_fractionate
         (adic_completion_ring (ring_of_integers k) u)
         {a | ring_regular
                (adic_completion_ring (ring_of_integers k) u) a}) a)`]
   GL2_IWAHORI_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC
   `ring_mat2 (a:num->A->bool)
      (ring_0 (adic_completion_ring (ring_of_integers k) u))
      (ring_0 (adic_completion_ring (ring_of_integers k) u))
      a` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT; RING_MATRIX_MAP_MAT2;
               RING_UNIT_IN_CARRIER; RING_0; RING_DIVIDES_0]);;

(* The local idele of a unit of the completed field is a unit idele (its     *)
(* scalar matrix is an embedded element of GL2 of the completed field).      *)

let CBDREG3_LOCAL_IDELE_UNIT = prove
 (`!(k:A ring) (u:A->bool) (t:reg3_lf).
        ring_unit (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)) t
        ==> ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              RESTRICTION
               {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
               (\Q. if Q = u then t
                    else ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(INST_TYPE [`:2`,`:N`] IN_GENERAL_LINEAR_GROUP_SCALAR)] THEN
  REWRITE_TAC[GSYM CBDREG3_EMBED_SCALAR] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_mat2 (t:reg3_lf)
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      t` o CONJUNCT1) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]);;

(* A Hecke character with a nonzero member of a class space of a level that  *)
(* is Iwahori at u is unramified at u.                                       *)

let REG_IWAHORI_CHARACTER_UNRAMIFIED = prove
 (`!(k:A ring) s0 xc lev s chis tb u v.
        number_field k /\ cbd_level k s lev /\ u IN s /\
        cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s chis tb /\
        ~(v = (\gx. Cx(&0)))
        ==> hecke_unramified_at k xc u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `gx:reg3_ad^2^2`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDREG3_MEMBER_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cen" o MATCH_MP
    CBDREG3_MEMBER_CENTRAL) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "off") (LABEL_TAC "rinv" o CONJUNCT2)))) THEN
  SUBGOAL_THEN
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character] THEN
  X_GEN_TAC `t:reg3_lf` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `t:reg3_lf`]
    CBDREG3_SCALAR_UNIT_IWAHORI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)) (t:reg3_lf)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 (t:reg3_lf)
        (ring_0 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
        (ring_0 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
        t IN
      group_carrier(general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))`
    MP_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET];
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `t:reg3_lf`]
    CBDREG3_LOCAL_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "cen" (MP_TAC o SPECL
   [`(ring_1(infinite_adele_ring k),
      RESTRICTION
       {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
       (\Q. if Q = u then (t:reg3_lf)
            else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) Q))))`;
    `gx:reg3_ad^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `(ring_1(infinite_adele_ring k),
      RESTRICTION
       {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
       (\Q. if Q = u then (t:reg3_lf)
            else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) Q))))`;
    `gx:reg3_ad^2^2`] RING_MATRIX_SCALAR_CENTRAL) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MATRIX_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM CBDREG3_EMBED_SCALAR] THEN
  REMOVE_THEN "rinv" (MP_TAC o SPECL
   [`gx:reg3_ad^2^2`;
    `ring_mat2 (t:reg3_lf)
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      (ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
      t`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `a:complex =
    (xc:reg3_ad->complex)
     (ring_1(infinite_adele_ring k),
      RESTRICTION
       {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
       (\Q. if Q = u then (t:reg3_lf)
            else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) Q))))` THEN
  UNDISCH_TAC `~((v:reg3_ad^2^2->complex) gx = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The relation cbd_iwahori_om k u (cbd_iwahori_om k u v) =                  *)
(* xc(uniformizer_idele k u) * v on the class space (rest of clause (c)):    *)
(* the square of the normalizing element is the scalar matrix of the         *)
(* irreducible element p, and the character is unramified at u.              *)
(* ========================================================================= *)

(* An irreducible element of a DVR has valuation 1 and its image in the      *)
(* field of fractions is a unit.                                             *)

let DVR_IRREDUCIBLE_VALUATION = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m p.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        ring_irreducible r p
        ==> ring_unit k (h p) /\ dedekind_valuation (r,k) h m (h p) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN `~(p:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `m = ideal_generated r {p:A}` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
    UNDISCH_TAC `ring_irreducible r (p:A)` THEN
    UNDISCH_TAC `DVR (r:A ring)` THEN
    REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN
    MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  SUBGOAL_THEN `~(ideal_generated r {p:A} = {ring_0 r})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IDEAL_GENERATED_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME]);;

(* At the place u: the irreducible element chosen in cbd_iwahori.            *)

let CBDREG3_UNIFORMIZER_VALUATION = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> ring_unit (fraction_ring
                        (adic_completion_ring (ring_of_integers k) u))
            (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq)) /\
            dedekind_valuation
             (adic_completion_ring (ring_of_integers k) u,
              fraction_ring(adic_completion_ring (ring_of_integers k) u))
             (ring_fractionate
               (adic_completion_ring (ring_of_integers k) u)
               {a | ring_regular
                      (adic_completion_ring (ring_of_integers k) u) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) u)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))
           (ring_fractionate
             (adic_completion_ring (ring_of_integers k) u)
             {a | ring_regular
                    (adic_completion_ring (ring_of_integers k) u) a}
             (@wq. ring_irreducible
                     (adic_completion_ring (ring_of_integers k) u) wq)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o cbdreg3_conjunct "maximal_ideal") THEN
  CBDREG3_PLACE_TAC THEN
  MATCH_MP_TAC DVR_IRREDUCIBLE_VALUATION THEN ASM_REWRITE_TAC[]);;

(* The irreducible element in the completed field and its local idele, as    *)
(* terms.                                                                    *)

let cbdreg3_pi = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (ring_fractionate
       (adic_completion_ring (ring_of_integers k) u)
       {a | ring_regular
              (adic_completion_ring (ring_of_integers k) u) a}
       (@wq. ring_irreducible
               (adic_completion_ring (ring_of_integers k) u) wq))`)
and cbdreg3_lid_pi = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     (ring_1(infinite_adele_ring k),
      RESTRICTION
       {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
       (\Q. if Q = u then (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq))
            else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) Q))))`);;

(* The square of cbd_iwahori_om is the multiplication by the value of the    *)
(* character at the local idele of the irreducible element.                  *)

let CBDREG3_OM_SQUARE_LOCAL = prove
 (`!(k:A ring) s0 xc (u:A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        v IN cbd_cont_members k s0 xc /\
        (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
              ==> v gx = Cx(&0)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> cbd_iwahori_om k u (cbd_iwahori_om k u v) =
            (\gx. xc
          (ring_1(infinite_adele_ring k),
           RESTRICTION
            {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
            (\Q. if Q = u then (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) Q)))) *
                  v gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_iwahori_om] THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  CBDREG3_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `((finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_fractionate
                (adic_completion_ring (ring_of_integers k) u)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) u) a}
                (@wq. ring_irreducible
                        (adic_completion_ring (ring_of_integers k) u) wq))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u))))))
     :reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (ring_mat2
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`]
    CBDREG3_OM_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `cbd_iwahori_om (k:A ring) u v`;
    `gx:reg3_ad^2^2`] CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `v:reg3_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (ring_mat2
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u))))))`]
   CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL cbdreg3_place_terms GL2_IWAHORI_NORMALIZER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sq" o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; cbdreg3_pi]
    CBDREG3_LOCAL_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (gx:reg3_ad^2^2)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))))))
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (ring_mat2
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))))) =
    ring_matrix_mul (adele_ring k)
      (ring_matrix_scalar (adele_ring k)
        (ring_1(infinite_adele_ring k),
         RESTRICTION
          {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
          (\Q. if Q = u then (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               else ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) Q)))))
      gx`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; cbdreg3_lid_pi; `gx:reg3_ad^2^2`]
     RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MATRIX_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM CBDREG3_EMBED_SCALAR] THEN
    REMOVE_THEN "sq" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CBDREG3_MEMBER_CENTRAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Clause (c) for cbd_iwahori_om: on the class space its square is the       *)
(* multiplication by xc(uniformizer_idele k u) (for a nonzero member the     *)
(* character is unramified at u, so its value at the local idele of the      *)
(* irreducible element is its value at uniformizer_idele k u).               *)

let CBDREG3_OM_SQUARE = prove
 (`!(k:A ring) s0 xc lev s chis tb u (v:reg3_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
        u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s chis tb
        ==> cbd_iwahori_om k u (cbd_iwahori_om k u v) =
            (\gx. xc(uniformizer_idele k u) * v gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDREG3_MEMBER_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:reg3_ad^2^2->bool`; `xc:reg3_ad->complex`; `u:A->bool`;
    `v:reg3_ad^2^2->complex`] CBDREG3_OM_SQUARE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `v = (\gx:reg3_ad^2^2. Cx(&0))` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL REG_IWAHORI_CHARACTER_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:reg3_ad->complex`; `u:A->bool`; cbdreg3_pi]
    HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE) THEN
  REWRITE_TAC[hecke_local_character] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* The operators at two different primes commute (clause (f)): elements      *)
(* embedded at different primes commute (FINITE_GL_EMBEDDING_LOCAL_COMM).    *)
(* ========================================================================= *)

let CBDREG3_EMBED_SWAP = prove
 (`!(k:A ring) (u:A->bool) (u':A->bool) (z:reg3_lf^2^2) (z':reg3_lf^2^2)
    (gx:reg3_ad^2^2).
        ~(u = u') /\
        z IN group_carrier(general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u))) /\
        z' IN group_carrier(general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u'))) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) gx
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) u z)))
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) u' z')) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) gx
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) u' z')))
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) u z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `u':A->bool`; `z:reg3_lf^2^2`;
                 `z':reg3_lf^2^2`] FINITE_GL_EMBEDDING_LOCAL_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[GSYM GENERAL_LINEAR_GROUP_MUL_ASSOC]);;

(* The data of cbd_iwahori_s at u with the representatives in GL2 of the     *)
(* completed field.                                                          *)

let CBDREG3_S_DATA_CARRIER = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> ?(c:(num->A->bool)->bool) (rs:(num->A->bool)->reg3_lf^2^2).
          FINITE c /\
          hecke_coset_system
            (general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
            (cbd_iwahori k u)
            (ring_mat2
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u))))
            c rs /\
          (!b. b IN c
               ==> rs b IN
                   group_carrier(general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))) /\
          (!(v:reg3_ad^2^2->complex) gx.
             (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN cbd_iwahori k u
                    ==> v(ring_matrix_mul (adele_ring k) x
                          (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) u y))) =
                        v x) /\
             gx IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_iwahori_s k u v gx =
                 vsum c
                  (\b. v(ring_matrix_mul (adele_ring k) gx
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u (rs b))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(num->A->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `rs:(num->A->bool)->reg3_lf^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] STF_LOCAL_INTEGRAL_SET_ID) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[SUBSET]);;

(* The operators at two different primes commute on functions that are,      *)
(* with their images, right invariant under both Iwahori groups.             *)

let CBDREG3_S_S_COMMUTE = prove
 (`!(k:A ring) (u:A->bool) (u':A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        number_field k /\ prime_ideal (ring_of_integers k) u' /\
        ~(u' = {ring_0 k}) /\
        ~(u = u') /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> (cbd_iwahori_s k u' v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   (cbd_iwahori_s k u' v) x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> (cbd_iwahori_s k u v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   (cbd_iwahori_s k u v) x)
        ==> cbd_iwahori_s k u (cbd_iwahori_s k u' v) =
            cbd_iwahori_s k u' (cbd_iwahori_s k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_iwahori_s]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs:(num->A->bool)->reg3_lf^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_S_DATA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs':(num->A->bool)->reg3_lf^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv")))))) THEN
  REMOVE_THEN "du" (fun th ->
    MP_TAC(ISPEC `v:reg3_ad^2^2->complex` th) THEN
    MP_TAC(ISPECL
     [`cbd_iwahori_s (k:A ring) u' (v:reg3_ad^2^2->complex)`;
      `gx:reg3_ad^2^2`] th)) THEN
  REMOVE_THEN "dv" (fun th ->
    MP_TAC(ISPEC `v:reg3_ad^2^2->complex` th) THEN
    MP_TAC(ISPECL
     [`cbd_iwahori_s (k:A ring) u (v:reg3_ad^2^2->complex)`;
      `gx:reg3_ad^2^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "dv") THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "du") THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  TRANS_TAC EQ_TRANS
   `vsum c (\b:reg3_ix. vsum c' (\b':reg3_ix.
      (v:reg3_ad^2^2->complex)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k) gx
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) u
               ((rs:reg3_rs) b))))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u'
             ((rs':reg3_rs) b'))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "dv" MATCH_MP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(b:reg3_ix) (b':reg3_ix).
      (v:reg3_ad^2^2->complex)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k) gx
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) u
               ((rs:reg3_rs) b))))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u'
             ((rs':reg3_rs) b'))))`;
    `c:(num->A->bool)->bool`; `c':(num->A->bool)->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b':num->A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `vsum c (\b:reg3_ix.
      (v:reg3_ad^2^2->complex)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k) gx
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) u'
               ((rs':reg3_rs) b'))))
         (finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) u
             ((rs:reg3_rs) b)))))` THEN
  CONJ_TAC THENL
   [USE_THEN "du" MATCH_MP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDREG3_EMBED_SWAP THEN ASM_SIMP_TAC[]]);;

let CBDREG3_S_OM_COMMUTE = prove
 (`!(k:A ring) (u:A->bool) (u':A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        number_field k /\ prime_ideal (ring_of_integers k) u' /\
        ~(u' = {ring_0 k}) /\
        ~(u = u') /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> (cbd_iwahori_om k u' v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   (cbd_iwahori_om k u' v) x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> (cbd_iwahori_s k u v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   (cbd_iwahori_s k u v) x)
        ==> cbd_iwahori_s k u (cbd_iwahori_om k u' v) =
            cbd_iwahori_om k u' (cbd_iwahori_s k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_iwahori_s; cbd_iwahori_om]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
   (X_CHOOSE_THEN `rs:(num->A->bool)->reg3_lf^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u' (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u')
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u') a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u') wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u':A->bool`; `cbd_iwahori_s (k:A ring) u v`;
    `gx:reg3_ad^2^2`] CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "du" (fun th ->
    MP_TAC(ISPECL
     [`v:reg3_ad^2^2->complex`;
      `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u' (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u')
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u') a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u') wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u'))))))`]
     th) THEN
    MP_TAC(ISPECL
     [`cbd_iwahori_om (k:A ring) u' (v:reg3_ad^2^2->complex)`;
      `gx:reg3_ad^2^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num->A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u':A->bool`; `v:reg3_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u
          ((rs:reg3_rs) b)))`] CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CBDREG3_EMBED_SWAP THEN ASM_SIMP_TAC[]);;

let CBDREG3_OM_OM_COMMUTE = prove
 (`!(k:A ring) (u:A->bool) (u':A->bool) (v:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        number_field k /\ prime_ideal (ring_of_integers k) u' /\
        ~(u' = {ring_0 k}) /\
        ~(u = u') /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   v x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> (cbd_iwahori_om k u' v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   (cbd_iwahori_om k u' v) x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u'
               ==> (cbd_iwahori_om k u v)(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u' y))) =
                   (cbd_iwahori_om k u v) x)
        ==> cbd_iwahori_om k u (cbd_iwahori_om k u' v) =
            cbd_iwahori_om k u' (cbd_iwahori_om k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_iwahori_om]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_TRANSLATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `u':A->bool`] CBDREG3_OM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "dv") THEN DISCH_THEN(LABEL_TAC "du") THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u' (ring_mat2
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u')
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u') a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u') wq))
                (ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) u')))))) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (ring_mat2
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "du" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "dv" (fun th -> ASM_SIMP_TAC[th]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CBDREG3_EMBED_SWAP THEN ASM_SIMP_TAC[]);;

(* Members of the class space are right invariant under the embedded         *)
(* Iwahori group at every prime where the level is Iwahori.                  *)

let CBDREG3_MEMBER_RINV = prove
 (`!(k:A ring) s0 xc lev s chis tb u (v:reg3_ad^2^2->complex).
        v IN cbd_class_space k s0 xc lev s chis tb /\
        cbd_iwahori_at k u lev
        ==> (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN cbd_iwahori k u
                   ==> v(ring_matrix_mul (adele_ring k) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u y))) =
                       v x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CBDREG3_MEMBER_FACTS) THEN SIMP_TAC[]);;

let CBDREG3_RINV_TAC tu tv =
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [tu; tv]) CBDREG3_MEMBER_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* Clause (f): on a class space the operators of two different primes where  *)
(* the level is Iwahori commute.                                             *)

let CBDREG3_COMMUTE_CLASS = prove
 (`!(k:A ring) alpha beta s0 xc lev s tb (u:A->bool) (u':A->bool)
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\
        u IN s /\ u' IN s /\ ~(u = u') /\
        cbd_iwahori_at k u lev /\ cbd_iwahori_at k u' lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> cbd_iwahori_s k u (cbd_iwahori_s k u' v) =
            cbd_iwahori_s k u' (cbd_iwahori_s k u v) /\
            cbd_iwahori_s k u (cbd_iwahori_om k u' v) =
            cbd_iwahori_om k u' (cbd_iwahori_s k u v) /\
            cbd_iwahori_om k u (cbd_iwahori_om k u' v) =
            cbd_iwahori_om k u' (cbd_iwahori_om k u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u':A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_iwahori_s k u (v:reg3_ad^2^2->complex) IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
    cbd_iwahori_s k u' v IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
    cbd_iwahori_om k u v IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
    cbd_iwahori_om k u' v IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDREG3_S_MEMBER; MATCH_MP_TAC CBDREG3_S_MEMBER;
      MATCH_MP_TAC CBDREG3_OM_MEMBER; MATCH_MP_TAC CBDREG3_OM_MEMBER] THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CBDREG3_RINV_TAC `u:A->bool` `v:reg3_ad^2^2->complex` THEN
  CBDREG3_RINV_TAC `u':A->bool` `v:reg3_ad^2^2->complex` THEN
  CBDREG3_RINV_TAC `u:A->bool`
   `cbd_iwahori_s (k:A ring) u' (v:reg3_ad^2^2->complex)` THEN
  CBDREG3_RINV_TAC `u':A->bool`
   `cbd_iwahori_s (k:A ring) u (v:reg3_ad^2^2->complex)` THEN
  CBDREG3_RINV_TAC `u:A->bool`
   `cbd_iwahori_om (k:A ring) u' (v:reg3_ad^2^2->complex)` THEN
  CBDREG3_RINV_TAC `u':A->bool`
   `cbd_iwahori_om (k:A ring) u (v:reg3_ad^2^2->complex)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDREG3_S_S_COMMUTE; MATCH_MP_TAC CBDREG3_S_OM_COMMUTE;
    MATCH_MP_TAC CBDREG3_OM_OM_COMMUTE] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Clause (d): the operators commute with conv_op of the pure test functions *)
(* whose component at u is a multiple of the indicator of the Iwahori group. *)
(* ========================================================================= *)

(* A test function with a unit factorization over s', at a point y1 that     *)
(* agrees with y away from the prime u of s': the value is the component     *)
(* function at u, at the component of y1 at u, times a factor that depends   *)
(* on y only (after STA_BRIDGE_FACTOR).                                      *)

let CBDREG3_UNIT_FACT_AT = prove
 (`!(k:A ring) s' (u:A->bool) f fa fb fs (y:reg3_ad^2^2).
        number_field k /\ FINITE s' /\ u IN s' /\
        (!q. q IN s'
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa fb fs /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ?t. !y1. y1 IN group_carrier(general_linear_group(adele_ring k)) /\
                     ring_matrix_map FST y1 = ring_matrix_map FST y /\
                     (!q. prime_ideal (ring_of_integers k) q /\
                          ~(q = {ring_0 k}) /\ ~(q = u)
                          ==> ring_matrix_map (\x. x q)
                                (ring_matrix_map SND y1) =
                              ring_matrix_map (\x. x q)
                                (ring_matrix_map SND y))
                     ==> f y1 =
                         fs u (ring_matrix_map (\x. x u)
                                (ring_matrix_map SND y1)) * t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP STA_UNIT_FACT) ASSUME_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "f4") (CONJUNCTS_THEN2 (LABEL_TAC "f5")
      (LABEL_TAC "f6"))))) THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s')
        ==> ring_matrix_map (\x. x q)
              (ring_matrix_map SND (y:reg3_ad^2^2)) IN
            local_integral_set (k:A ring) q`
  THENL
   [EXISTS_TAC
     `(fa:((A->complex)->complex)^2^2->complex)
        (ring_matrix_map FST (y:reg3_ad^2^2)) *
      cproduct (s' DELETE u)
        (\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
               (ring_matrix_map (\x. x q) (ring_matrix_map SND y)))` THEN
    X_GEN_TAC `y1:reg3_ad^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ag"))) THEN
    USE_THEN "f6" (MP_TAC o SPEC `y1:reg3_ad^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "f4" (MP_TAC o SPEC `ring_matrix_map SND (y1:reg3_ad^2^2)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(q:A->bool = u)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "ag" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
             (ring_matrix_map (\x. x q)
               (ring_matrix_map SND (y1:reg3_ad^2^2)))`;
      `s':(A->bool)->bool`; `u:A->bool`] CPRODUCT_DELETE_GEN) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `cproduct (s' DELETE u)
        (\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
               (ring_matrix_map (\x. x q)
                 (ring_matrix_map SND (y1:reg3_ad^2^2)))) =
      cproduct (s' DELETE u)
        (\q. fs q
               (ring_matrix_map (\x. x q)
                 (ring_matrix_map SND (y:reg3_ad^2^2))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      USE_THEN "pr" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "ag" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(q0:A->bool = u)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `Cx(&0)` THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  X_GEN_TAC `y1:reg3_ad^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ag"))) THEN
  USE_THEN "f6" (MP_TAC o SPEC `y1:reg3_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  USE_THEN "f5" MATCH_MP_TAC THEN EXISTS_TAC `q0:A->bool` THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  USE_THEN "ag" (MP_TAC o SPEC `q0:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The same for the products with an embedded element z of GL2 of the        *)
(* completed field on either side.                                           *)

let CBDREG3_SLICE_TAC lab tm =
  USE_THEN "at" (MP_TAC o SPEC tm) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN lab (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN lab (MP_TAC o SPEC `u:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC;;

let CBDREG3_UNIT_FACT_SLICE = prove
 (`!(k:A ring) s' (u:A->bool) f fa fb fs (y:reg3_ad^2^2).
        number_field k /\ FINITE s' /\ u IN s' /\
        (!q. q IN s'
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa fb fs /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ?t. !z. z IN group_carrier(general_linear_group
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) u)))
                    ==> f(ring_matrix_mul (adele_ring k) y
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u z))) =
                        fs u
                         (ring_matrix_mul
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) u))
                           (ring_matrix_map (\x. x u)
                             (ring_matrix_map SND y)) z) * t /\
                        f(ring_matrix_mul (adele_ring k)
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u z)) y) =
                        fs u
                         (ring_matrix_mul
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) u)) z
                           (ring_matrix_map (\x. x u)
                             (ring_matrix_map SND y))) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `y:reg3_ad^2^2`] CBDREG3_UNIT_FACT_AT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:complex` THEN DISCH_THEN(LABEL_TAC "at") THEN
  X_GEN_TAC `z:reg3_lf^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `y:reg3_ad^2^2`; `z:reg3_lf^2^2`]
   STA_MUL_EMBED_COMPONENTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `y:reg3_ad^2^2`; `z:reg3_lf^2^2`]
   STA_EMBED_MUL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "c2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "c1"))) THEN
  CONJ_TAC THENL
   [CBDREG3_SLICE_TAC "c1"
     `ring_matrix_mul (adele_ring (k:A ring)) (y:reg3_ad^2^2)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (z:reg3_lf^2^2)))`;
    CBDREG3_SLICE_TAC "c2"
     `ring_matrix_mul (adele_ring (k:A ring))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (z:reg3_lf^2^2)))
        (y:reg3_ad^2^2)`]);;

(* cbd_regular_iwahori k u 0 is the indicator of the Iwahori group.          *)

let CBDREG3_REGULAR_ZERO = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> cbd_regular_iwahori k u 0 =
            (\x. if x IN cbd_iwahori k u then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cbd_regular_iwahori; ring_pow; GSYM RING_MATRIX_1_MAT2;
              GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
              hecke_indicator; COMPLEX_RING_CLAUSES] THEN
  ASM_SIMP_TAC[DOUBLE_COSET_ID]);;

(* What a pure test function with a unit factorization gives.                *)

let CBDREG3_TEST_FN_FACTS = prove
 (`!(k:A ring) chis lev s' f fa fb fs.
        cbd_pure_test_fn k chis lev s' f /\
        is_unit_factorization k s' f fa fb fs
        ==> FINITE s' /\
            (!q. q IN s'
                 ==> prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k})) /\
            is_bi_invariant_under k lev f /\
            is_factorizable_test_fn k
             (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                  then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP STF_UNIT_FACT_FACTORIZABLE));;

(* The component of a point of GL2 of the adeles at the prime u, and the     *)
(* common setting of the two pointwise identities: the place, the Iwahori    *)
(* group as a subgroup, the factor t of CBDREG3_UNIT_FACT_SLICE and the      *)
(* component function as the indicator of the Iwahori group.                 *)

let CBDREG3_POINTWISE_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP CBDREG3_TEST_FN_FACTS th)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:A->bool` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `y:reg3_ad^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "e1" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `y:reg3_ad^2^2`] CBDREG3_UNIT_FACT_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_REGULAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex` (LABEL_TAC "sl"));;

(* The test function at x * e(om)^-1 and at e(om)^-1 * x.                    *)

let cbdreg3_om_inv = snd(strip_abs
 `\(k:A ring) (u:A->bool).
     group_inv
      (general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))
      (ring_mat2
        (ring_0(fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))
        (ring_1(fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))
        (ring_fractionate
          (adic_completion_ring (ring_of_integers k) u)
          {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) u) a}
          (@wq. ring_irreducible
                  (adic_completion_ring (ring_of_integers k) u) wq))
        (ring_0(fraction_ring
          (adic_completion_ring (ring_of_integers k) u))))`);;

let CBDREG3_TEST_FN_OM_COMM = prove
 (`!(k:A ring) chis lev s' (u:A->bool) f fa fb fs c (y:reg3_ad^2^2).
        number_field k /\ u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> f(ring_matrix_mul (adele_ring k) y
               (group_inv (general_linear_group(adele_ring k))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))))))) =
            f(ring_matrix_mul (adele_ring k)
               (group_inv (general_linear_group(adele_ring k))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u))))))) y)`,
  CBDREG3_POINTWISE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "e1" (MP_TAC o SPEC cbdreg3_om) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  USE_THEN "sl" (MP_TAC o SPEC cbdreg3_om_inv) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_om;
    `ring_matrix_map (\x:reg3_fa. x (u:A->bool))
       (ring_matrix_map SND (y:reg3_ad^2^2))`]
   NORMALIZER_MUL_INV_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[STA_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The sums of the test function over a coset system of the double coset of  *)
(* the Weyl element: at x * e(r) and at e(r)^-1 * x.                         *)

let CBDREG3_TEST_FN_S_COMM = prove
 (`!(k:A ring) chis lev s' (u:A->bool) f fa fb fs c (cs:K->bool)
    (rs:K->reg3_lf^2^2) (y:reg3_ad^2^2).
        number_field k /\ u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE cs /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
          (ring_mat2
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u))))
          cs rs /\
        (!b. b IN cs
             ==> rs b IN
                 group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))))
        ==> vsum cs
             (\b. f(ring_matrix_mul (adele_ring k) y
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u (rs b))))) =
            vsum cs
             (\b. f(ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k))
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u (rs b)))) y))`,
  CBDREG3_POINTWISE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(c * t) *
    vsum cs
     (\b:K. if ring_matrix_mul
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))
                (ring_matrix_map (\x. x u)
                  (ring_matrix_map SND (y:reg3_ad^2^2)))
                ((rs:K->reg3_lf^2^2) b) IN cbd_iwahori k u
            then Cx(&1) else Cx(&0))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "sl" (MP_TAC o SPEC `(rs:K->reg3_lf^2^2) b`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_w; `cs:K->bool`;
    `rs:K->reg3_lf^2^2`;
    `ring_matrix_map (\x:reg3_fa. x (u:A->bool))
       (ring_matrix_map SND (y:reg3_ad^2^2))`]
   HECKE_COSET_SYSTEM_INDICATOR_SUM_INV) THEN
  ASM_REWRITE_TAC[STA_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `b:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "e1" (MP_TAC o SPEC `(rs:K->reg3_lf^2^2) b`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  USE_THEN "sl" (MP_TAC o SPEC
   `group_inv
     (general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
     ((rs:K->reg3_lf^2^2) b)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integrals of clause (d): conv_op of a function that is bi-invariant   *)
(* under the level is right invariant under the embedded Iwahori group; the  *)
(* translations of FLT/cbd_stf_action.ml (STA_TRANSLATE_INTEGRAL,            *)
(* STA_LEFT_TRANSLATE_INTEGRAL, STA_CONV_INTEGRABLE) in one statement.       *)
(* ------------------------------------------------------------------------- *)

let CBDREG3_CONV_OP_RINV = prove
 (`!(k:A ring) s lev (u:A->bool) f (v:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        is_bi_invariant_under k lev f
        ==> (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN cbd_iwahori k u
                   ==> (conv_op k f v)(ring_matrix_mul (adele_ring k) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) u y))) =
                       (conv_op k f v) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_lf^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `lev:reg3_ad^2^2->bool`; `f:reg3_ad^2^2->complex`;
    `v:reg3_ad^2^2->complex`] STF_CONV_OP_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP STF_LEVEL_FACTS th)]);
    DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  ASM_REWRITE_TAC[]);;

let CBDREG3_CONV_TRANSLATE = prove
 (`!(k:A ring) (v:reg3_ad^2^2->complex) f gx (a:reg3_ad^2^2).
        number_field k /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        is_factorizable_test_fn k
         (\x. if x IN group_carrier(general_linear_group(adele_ring k))
              then f x else Cx(&0)) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        a IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k) gx x) *
                  f(ring_matrix_mul (adele_ring k) x
                     (group_inv (general_linear_group(adele_ring k)) a))) /\
            measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x) a) * f x) =
            measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k) gx x) *
                  f(ring_matrix_mul (adele_ring k) x
                     (group_inv (general_linear_group(adele_ring k)) a))) /\
            measure_integrable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k) gx x) *
                  f(ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) a) x)) /\
            measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx a) x) * f x) =
            measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k) gx x) *
                  f(ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) a) x)) /\
            measure_integrable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x) a) * f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
    `gx:reg3_ad^2^2`; `a:reg3_ad^2^2`] STA_TRANSLATE_INTEGRAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
    `gx:reg3_ad^2^2`; `a:reg3_ad^2^2`] STA_LEFT_TRANSLATE_INTEGRAL) THEN
  ASM_REWRITE_TAC[cbdreg3_ga_mul] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`; `a:reg3_ad^2^2`]
   STA_CONTINUOUS_RIGHT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\z. (v:reg3_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) z (a:reg3_ad^2^2))`;
    `f:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] STA_CONV_INTEGRABLE) THEN
  ASM_REWRITE_TAC[]);;

(* The common opening of the two commutation lemmas: the facts of the test   *)
(* function, the prime u, the right invariance of conv_op k f v.             *)

let CBDREG3_CONV_SETUP_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rinv")))))))) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP CBDREG3_TEST_FN_FACTS th)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:A->bool` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `v:reg3_ad^2^2->complex`]
   CBDREG3_CONV_OP_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "crinv") THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `gx:reg3_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[conv_op; cbd_iwahori_om; cbd_iwahori_s]];;

(* cbd_iwahori_om commutes with conv_op.                                     *)

let CBDREG3_CONV_OM = prove
 (`!(k:A ring) chis s lev s' (u:A->bool) f fa fb fs c
    (v:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> conv_op k f (cbd_iwahori_om k u v) =
            cbd_iwahori_om k u (conv_op k f v)`,
  CBDREG3_CONV_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "e1" (MP_TAC o SPEC cbdreg3_om) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u (ring_mat2
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_1(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) u)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) u) a}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) u) wq))
               (ring_0(fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `conv_op (k:A ring) f v`; `gx:reg3_ad^2^2`]
   CBDREG3_OM_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "crinv" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution; cbdreg3_ga_mul] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral
     (@m. haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k)
                                     (adele_topology k)) m)
     (\y. (v:reg3_ad^2^2->complex)
           (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) gx y)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u))))))) *
          f y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
    X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDREG3_OM_TRANSLATE THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN
    USE_THEN "rinv" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
    `gx:reg3_ad^2^2`; mk_comb(cbdreg3_emb,cbdreg3_om)]
   CBDREG3_CONV_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
  X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL CBDREG3_TEST_FN_OM_COMM) THEN ASM_REWRITE_TAC[]);;

(* The function r |-> INT v((gx * x) * e(r)) * f x on GL2 of the completed   *)
(* field is invariant under the Iwahori group on both sides (on the right    *)
(* since v is; on the left by the substitution x |-> x * e(i)^-1 and the     *)
(* invariance of f under the level).                                         *)

let CBDREG3_RT_INVARIANT = prove
 (`!(k:A ring) s lev (u:A->bool) f (v:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        is_bi_invariant_under k lev f /\
        is_factorizable_test_fn k
         (\x. if x IN group_carrier(general_linear_group(adele_ring k))
              then f x else Cx(&0)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> !r i.
           r IN group_carrier(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))) /\
           i IN cbd_iwahori k u
           ==> measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   (group_mul
           (general_linear_group
             (fraction_ring
               (adic_completion_ring (ring_of_integers k) u)))
                   r i)))) *
                  f x) =
               measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   r))) *
                  f x) /\
               measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   (group_mul
           (general_linear_group
             (fraction_ring
               (adic_completion_ring (ring_of_integers k) u)))
                   i r)))) *
                  f x) =
               measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. v(ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k) gx x)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   r))) *
                  f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bi")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rinv")))))))))) THEN
  MAP_EVERY X_GEN_TAC [`r:reg3_lf^2^2`; `i:reg3_lf^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(i:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  SUBGOAL_THEN
   `(finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) u (r:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) u (i:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
    X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) (gx:reg3_ad^2^2) y)
        (ring_matrix_mul (adele_ring k)
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) u
              (r:reg3_lf^2^2)))
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) u
              (i:reg3_lf^2^2)))) =
      ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) gx y)
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) u
              (r:reg3_lf^2^2))))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            (i:reg3_lf^2^2)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
      ALL_TAC] THEN
    USE_THEN "rinv" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (r:reg3_lf^2^2))):reg3_ad^2^2`]
   STA_CONTINUOUS_RIGHT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\z. (v:reg3_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) z
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) u
                 (r:reg3_lf^2^2))))`;
    `f:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (i:reg3_lf^2^2))):reg3_ad^2^2`]
   CBDREG3_CONV_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tr" o CONJUNCT1 o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral
     (@m. haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k)
                                     (adele_topology k)) m)
     (\x. (v:reg3_ad^2^2->complex)
           (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) gx x)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   (i:reg3_lf^2^2))))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) u
                 (r:reg3_lf^2^2)))) *
          f x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
    X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  USE_THEN "tr" SUBST1_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
  X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  USE_THEN "bi" (MP_TAC o SPECL
   [`group_inv (general_linear_group(adele_ring (k:A ring)))
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u
          (i:reg3_lf^2^2))):reg3_ad^2^2`;
    `y:reg3_ad^2^2`] o GEN_REWRITE_RULE I [is_bi_invariant_under]) THEN
  REWRITE_TAC[cbdreg3_ga_mul] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP STF_LEVEL_FACTS th)]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  ASM_REWRITE_TAC[]);;

(* The Haar measure of GL2 of the adeles as a term.                          *)

let cbdreg3_haar = snd(strip_abs
 `\(k:A ring).
     (@m. haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k)
                                     (adele_topology k)) m)
     :(reg3_ad^2^2)measure_space`);;

(* The integral of the sum of the right translates of v by a coset system    *)
(* of the double coset of the Weyl element against f is the sum of the       *)
(* integrals of v against the translates x |-> f(x * e(r)): the function     *)
(* of CBDREG3_RT_INVARIANT has the same sum over the representatives and     *)
(* over their inverses (HECKE_COSET_SYSTEM_SUM_INV).                         *)

let CBDREG3_CONV_S_LEFT = prove
 (`!(k:A ring) s lev (u:A->bool) f (v:reg3_ad^2^2->complex) gx
    (cs:K->bool) (rs:K->reg3_lf^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        is_bi_invariant_under k lev f /\
        is_factorizable_test_fn k
         (\x. if x IN group_carrier(general_linear_group(adele_ring k))
              then f x else Cx(&0)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE cs /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
          (ring_mat2
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_1(fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
            (ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) u))))
          cs rs /\
        (!b. b IN cs
             ==> rs b IN
                 group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> measure_integral
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\x. vsum cs
                   (\b. v(ring_matrix_mul (adele_ring k)
                           (ring_matrix_mul (adele_ring k) gx x)
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u
                         (rs b))))) *
                  f x) =
            vsum cs
             (\b. measure_integral
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)
                   (\x. v(ring_matrix_mul (adele_ring k) gx x) *
                        f(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u
                         (rs b))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "rinv" o check (fun th ->
    is_forall(concl th) && is_forall(snd(dest_forall(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "rc" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "e1" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MP_TAC(ISPECL
   [cbdreg3_haar;
    `\(b:K) (x:reg3_ad^2^2).
        (v:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_mul (adele_ring k) gx x)
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) u
               ((rs:K->reg3_lf^2^2) b)))) *
        (f:reg3_ad^2^2->complex) x`;
    `cs:K->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `(finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           ((rs:K->reg3_lf^2^2) b))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_w; `cs:K->bool`;
    `rs:K->reg3_lf^2^2`;
    `\r:reg3_lf^2^2.
        measure_integral
         (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                                         (adele_topology k)) m)
         (\x. (v:reg3_ad^2^2->complex)
               (ring_matrix_mul (adele_ring (k:A ring))
                 (ring_matrix_mul (adele_ring k) gx x)
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u
                     r))) *
              (f:reg3_ad^2^2->complex) x)`]
   HECKE_COSET_SYSTEM_SUM_INV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDREG3_RT_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "e1" (MP_TAC o SPEC `(rs:K->reg3_lf^2^2) b`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
    `gx:reg3_ad^2^2`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u
          ((rs:K->reg3_lf^2^2) b))):reg3_ad^2^2`]
   CBDREG3_CONV_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN SIMP_TAC[]);;

(* cbd_iwahori_s commutes with conv_op.                                      *)

let CBDREG3_CONV_S = prove
 (`!(k:A ring) chis s lev s' (u:A->bool) f fa fb fs c
    (v:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> conv_op k f (cbd_iwahori_s k u v) =
            cbd_iwahori_s k u (conv_op k f v)`,
  CBDREG3_CONV_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:reg3_ix->bool` (X_CHOOSE_THEN `rs:reg3_rs`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rc") (LABEL_TAC "ds")))))) THEN
  SUBGOAL_THEN
   `!b. b IN cs
        ==> (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) u
                ((rs:reg3_rs) b))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) u
                  ((rs:reg3_rs) b))) IN
            group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "eg") THENL
   [X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `b:reg3_ix`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  USE_THEN "ds" (MP_TAC o SPECL
   [`conv_op (k:A ring) f (v:reg3_ad^2^2->complex)`; `gx:reg3_ad^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "crinv" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum cs
     (\b:reg3_ix.
        measure_integral
         (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                                         (adele_topology k)) m)
         (\x. (v:reg3_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx x) *
              f(ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) u
                       ((rs:reg3_rs) b)))) x)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "eg" (MP_TAC o SPEC `b:reg3_ix`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[conv_op; right_convolution; cbdreg3_ga_mul] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `(finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           ((rs:reg3_rs) b))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution; cbdreg3_ga_mul] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral
     (@m. haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k)
                                     (adele_topology k)) m)
     (\x. vsum cs
           (\b:reg3_ix.
              (v:reg3_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k) gx x)
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u
                     ((rs:reg3_rs) b))))) *
          f x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
    X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "ds" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN
    USE_THEN "rinv" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `v:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`;
    `cs:reg3_ix->bool`; `rs:reg3_rs`] CBDREG3_CONV_S_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [cbdreg3_haar;
    `\(b:reg3_ix) (x:reg3_ad^2^2).
        (v:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) gx x) *
        (f:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring k) x
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) u
               ((rs:reg3_rs) b))))`;
    `cs:reg3_ix->bool`] MEASURE_INTEGRAL_VSUM) THEN
  MP_TAC(ISPECL
   [cbdreg3_haar;
    `\(b:reg3_ix) (x:reg3_ad^2^2).
        (v:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) gx x) *
        (f:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring k))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) u
                 ((rs:reg3_rs) b)))) x)`;
    `cs:reg3_ix->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
    USE_THEN "eg" (MP_TAC o SPEC `b:reg3_ix`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `(finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           ((rs:reg3_rs) b))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
    USE_THEN "eg" (MP_TAC o SPEC `b:reg3_ix`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `group_inv (general_linear_group(adele_ring (k:A ring)))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            ((rs:reg3_rs) b))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
  X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chis:((A->real)->complex^2^2->complex)->bool`;
    `lev:reg3_ad^2^2->bool`; `s':(A->bool)->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `c:complex`; `cs:reg3_ix->bool`; `rs:reg3_rs`; `y:reg3_ad^2^2`]
   CBDREG3_TEST_FN_S_COMM) THEN
  ASM_REWRITE_TAC[]);;

(* Clause (d) on the class space.                                            *)

let CBDREG3_CONV_CLASS = prove
 (`!(k:A ring) s0 xc lev s tb (u:A->bool) s' c f fa fb fs
    (v:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ cbd_iwahori_at k u lev /\
        u IN s' /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s' f /\
        is_unit_factorization k s' f fa fb fs /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k f (cbd_iwahori_s k u v) =
            cbd_iwahori_s k u (conv_op k f v) /\
            conv_op k f (cbd_iwahori_om k u v) =
            cbd_iwahori_om k u (conv_op k f v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDREG3_CONV_S; MATCH_MP_TAC CBDREG3_CONV_OM] THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_ktypes (k:A ring)`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`;
    `s':(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `c:complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Clause (e): the adjoints of the two operators for the weighted pairing.   *)
(* ========================================================================= *)

(* The weighted pairing is the inner product of the continuous members       *)
(* (GPS_WEIGHTED_INTEGRAL, GPS_CONT_MEMBERS_IPS_SPACE), with the arguments   *)
(* exchanged; its rules on the continuous members.                           *)

let CBDREG3_PAIR_IP = prove
 (`!(k:A ring) alpha beta s0 md (a:reg3_ad^2^2->complex) b.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==>
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. a x * cnj(b x) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md))) =
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(b x) * a x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `md:real`; `\x:reg3_ad^2^2. cnj(b x) * (a x:complex)`]
   GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CBDREG3_PAIR_IPS = prove
 (`!(k:A ring) alpha beta s0 xc md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc
        ==> (\x. Cx(&0)) IN cbd_cont_members k s0 xc /\
            (!a b. a IN cbd_cont_members k s0 xc /\
                   b IN cbd_cont_members k s0 xc
                   ==> (\x. a x + b x) IN cbd_cont_members k s0 xc) /\
            (!z a. a IN cbd_cont_members k s0 xc
                   ==> (\x. z * a x) IN cbd_cont_members k s0 xc) /\
            (!a b. a IN cbd_cont_members k s0 xc /\
                   b IN cbd_cont_members k s0 xc
                   ==>
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. b x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              cnj
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(b x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md)))) /\
            (!a b c.
                a IN cbd_cont_members k s0 xc /\
                b IN cbd_cont_members k s0 xc /\
                c IN cbd_cont_members k s0 xc
                ==>
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. (\x. a x + b x) x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) +
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. b x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) /\
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj((\x. a x + b x) x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) +
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj(b x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md)))) /\
            (!z a c.
                a IN cbd_cont_members k s0 xc /\
                c IN cbd_cont_members k s0 xc
                ==>
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. (\x. z * a x) x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              z *
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) /\
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj((\x. z * a x) x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              cnj z *
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md)))) /\
            (!a. a IN cbd_cont_members k s0 xc
                 ==> real
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) /\
                     &0 <= Re
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) /\
                     (
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. a x * cnj(a x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
                      Cx(&0)
                      ==> a = (\x. Cx(&0)))) /\
            (!c. c IN cbd_cont_members k s0 xc
                 ==>
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. (\x. Cx(&0)) x * cnj(c x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              Cx(&0) /\
              (measure_integral
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) s0)
               (\x. c x * cnj((\x. Cx(&0)) x) *
                    Cx(idele_norm k
                        (ring_matrix_det (adele_ring k) x) rpow --md))) =
              Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`; `md:real`]
   CBDREG3_PAIR_IP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`] GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun ips ->
    let cl = CONJUNCTS(REWRITE_RULE[ips_space] ips) in
    let ipt = rand(concl ips) and mt = rand(rator(concl ips)) in
    ASSUME_TAC ips THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 cl);
      MATCH_ACCEPT_TAC(el 1 cl);
      MATCH_ACCEPT_TAC(el 2 cl);
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 3 cl) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(el 4 cl) THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [mt; ipt; `a:reg3_ad^2^2->complex`; `b:reg3_ad^2^2->complex`;
          `c:reg3_ad^2^2->complex`] IPS_INNER_LADD) THEN
        ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(el 5 cl) THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [mt; ipt; `z:complex`; `a:reg3_ad^2^2->complex`;
          `c:reg3_ad^2^2->complex`] IPS_INNER_LMUL) THEN
        ASM_REWRITE_TAC[]];
      GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `a:reg3_ad^2^2->complex` (el 6 cl)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MP_TAC(SPEC `a:reg3_ad^2^2->complex` (el 6 cl)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        DISCH_TAC THEN MATCH_MP_TAC(el 7 cl) THEN ASM_REWRITE_TAC[]];
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [mt; ipt; `c:reg3_ad^2^2->complex`] IPS_INNER_ZERO) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]));;

(* The carrier of the Haar measure restricted to the slab domain is the      *)
(* domain, inside GL2 of the adeles: two integrands that agree there have    *)
(* the same integral (SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS of the tree).     *)

let CBDREG3_SLAB_EQ_TAC =
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:reg3_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]];;

(* Right translation by y is adjoint to right translation by the inverse of  *)
(* y up to the factor (idele norm of det y) rpow md, for the cut-off         *)
(* translates of continuous members (the theorem                             *)
(* RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION of the      *)
(* tree).                                                                    *)

let CBDREG3_PAIR_TRANSLATE = prove
 (`!(k:A ring) alpha beta s0 xc md (a:reg3_ad^2^2->complex) b y.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        a IN cbd_cont_members k s0 xc /\ b IN cbd_cont_members k s0 xc /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==>
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
              then a(ring_matrix_mul (adele_ring k) x y)
              else Cx(&0)) *
                cnj((b x)) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md))) =
          Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow md) *
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (a x) *
                cnj((if x IN group_carrier(general_linear_group(adele_ring k))
              then b(ring_matrix_mul (adele_ring k) x
                      (group_inv (general_linear_group(adele_ring k)) y))
              else Cx(&0))) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cont_members; IN_ELIM_THM; cont_member_submodule;
              member_submodule; automorphic_function] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`; `md:real`]
   SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`; `a:reg3_ad^2^2->complex`;
    `b:reg3_ad^2^2->complex`; `y:reg3_ad^2^2`]
   RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [CBDREG3_SLAB_EQ_TAC; AP_TERM_TAC THEN CBDREG3_SLAB_EQ_TAC]);;

(* The cut-off right translate of a member of the class space by an          *)
(* embedded element at u is a continuous member (a member of the class       *)
(* space of a smaller level: CBDREG3_LEVEL_COMMON, STF_TRANSLATE_SHRINK).    *)

let CBDREG3_TRANSLATE_CONT = prove
 (`!(k:A ring) alpha beta s0 xc lev s tb (u:A->bool)
    (v:reg3_ad^2^2->complex) (r:reg3_lf^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev /\ u IN s /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        r IN group_carrier(general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
        ==> (\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
                 then v(ring_matrix_mul (adele_ring k) gx
                        (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) u r)))
                 else Cx(&0)) IN
            cbd_cont_members k s0 xc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `s:(A->bool)->bool`; `r:reg3_lf^2^2`]
   CBDREG3_EMBED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`;
    `{(finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) u
          (r:reg3_lf^2^2)))
      :reg3_ad^2^2}`]
   CBDREG3_LEVEL_COMMON) THEN
  ASM_REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `lev1:reg3_ad^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "conj")))) THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 5 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars;
    `v:reg3_ad^2^2->complex`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (r:reg3_lf^2^2)))
     :reg3_ad^2^2`;
    `lev1:reg3_ad^2^2->bool`; el 4 cbdreg3_cs_vars]
   STF_TRANSLATE_SHRINK) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
    USE_THEN "conj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP GPS_CLASS_MEMBER) THEN SIMP_TAC[]]);;

(* The determinant of an element of a level has idele norm 1                 *)
(* (GPSD_LEVEL_DET_NORM of FLT/cbd_gps_domain.ml), and so has the            *)
(* embedded Weyl element, whose square is the identity.                      *)

let cbdreg3_emb_w =
  rand(concl(BETA_CONV(mk_comb(cbdreg3_emb,cbdreg3_w))));;

let CBDREG3_WEYL_DET_NORM = prove
 (`!(k:A ring) (u:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> idele_norm k
             (ring_matrix_det (adele_ring k)
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) u (ring_mat2
                   (ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) u)))
                   (ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))))))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(MP_TAC o SPEC cbdreg3_w o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in") (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; cbdreg3_emb_w; cbdreg3_emb_w]
    IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "in" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [cbdreg3_ga; cbdreg3_emb_w] GROUP_MUL_RINV) THEN
  ANTS_TAC THENL [USE_THEN "in" ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbdreg3_ga_mul] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP IDELE_NORM_DET_GROUP_ID th]) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 < n /\ (n = &1 \/ n = -- &1) ==> n = &1`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "in" MP_TAC THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC REAL_RING]);;

(* A function that is invariant under u on both sides is constant on a       *)
(* double coset u d u.                                                       *)

let DOUBLE_COSET_BI_INVARIANT = prove
 (`!(G:A group) u d (ph:A->B) z.
        u subgroup_of G /\ d IN group_carrier G /\
        (!y i. y IN group_carrier G /\ i IN u
               ==> ph(group_mul G y i) = ph y /\
                   ph(group_mul G i y) = ph y) /\
        z IN group_setmul G (right_coset G u d) u
        ==> ph z = ph d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* The pairing of a finite sum of continuous members, in either argument.    *)

let CBDREG3_PAIR_VSUM = prove
 (`!(k:A ring) alpha beta s0 xc md (cs:K->bool)
    (ft:K->reg3_ad^2^2->complex) c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\
        c IN cbd_cont_members k s0 xc /\
        FINITE cs /\
        (!b. b IN cs ==> ft b IN cbd_cont_members k s0 xc)
        ==> (\x. vsum cs (\b. ft b x)) IN cbd_cont_members k s0 xc /\
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (vsum cs (\b. ft b x)) *
                cnj((c x)) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md))) =
            vsum cs (\b.
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (ft b x) *
                cnj((c x)) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md)))) /\
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (c x) *
                cnj((vsum cs (\b. ft b x))) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md))) =
            vsum cs (\b.
          (measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) s0)
           (\x. (c x) *
                cnj((ft b x)) *
                Cx(idele_norm k
                    (ring_matrix_det (adele_ring k) x) rpow --md))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`] CBDREG3_PAIR_IPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`cs:K->bool`,`cs:K->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0; el 0 cl] THEN
      MATCH_MP_TAC(el 7 cl) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b0:K`; `cs:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih ->
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th2 ->
        ASSUME_TAC th2 THEN STRIP_ASSUME_TAC(MP ih th2)))) THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    SUBGOAL_THEN
     `(\x. (ft:K->reg3_ad^2^2->complex) b0 x + vsum cs (\b. ft b x)) IN
      cbd_cont_members k s0 xc`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(el 1 cl) THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(ft:K->reg3_ad^2^2->complex) b0`;
      `\x. vsum cs (\b. (ft:K->reg3_ad^2^2->complex) b x)`;
      `c:reg3_ad^2^2->complex`] (el 4 cl)) THEN
    ASM_REWRITE_TAC[]));;

(* The function r |-> PAIR(T_r v1,v2) on GL2 of the completed field, T_r     *)
(* the cut-off right translation by e(r), is invariant under the Iwahori     *)
(* group on both sides: on the right since v1 is; on the left by             *)
(* CBDREG3_PAIR_TRANSLATE for e(i), an element of the level (determinant of  *)
(* idele norm 1), and the invariance of v2.                                  *)

let CBDREG3_PSI_SETUP_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v1:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       LABEL_TAC "o1" (el 2 (CONJUNCTS th)) THEN
                       LABEL_TAC "r1" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v2:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       LABEL_TAC "o2" (el 2 (CONJUNCTS th)) THEN
                       LABEL_TAC "r2" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`; `md:real`]
   SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"));;

let CBDREG3_PSI_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v1:reg3_ad^2^2->complex) v2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> !r i.
           r IN group_carrier(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))) /\
           i IN cbd_iwahori k u
           ==>
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
                then v1(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u
                           (group_mul
     (general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
           r i))))
                else Cx(&0)) *
              cnj((v2 x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
                then v1(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u
                           r)))
                else Cx(&0)) *
              cnj((v2 x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) /\
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
                then v1(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u
                           (group_mul
     (general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
           i r))))
                else Cx(&0)) *
              cnj((v2 x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
                then v1(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u
                           r)))
                else Cx(&0)) *
              cnj((v2 x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  CBDREG3_PSI_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:reg3_lf^2^2`; `i:reg3_lf^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i:reg3_lf^2^2) IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) u (r:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) u (i:reg3_lf^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CBDREG3_SLAB_EQ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "e2" (MP_TAC o SPECL [`r:reg3_lf^2^2`; `i:reg3_lf^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_ASSOC] THEN
    USE_THEN "r1" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 6 cbdreg3_cs_vars; `u:A->bool`; `v1:reg3_ad^2^2->complex`;
    `r:reg3_lf^2^2`] CBDREG3_TRANSLATE_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) u (i:reg3_lf^2^2))) IN
    (lev:reg3_ad^2^2->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (i:reg3_lf^2^2)))
     :reg3_ad^2^2`]
   GPSD_LEVEL_DET_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`;
    `(\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
          then (v1:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
                                     (local_gl_embedding (ring_of_integers k) u
                                       (r:reg3_lf^2^2))))
          else Cx(&0))`;
    `v2:reg3_ad^2^2->complex`;
    `(finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (i:reg3_lf^2^2)))
     :reg3_ad^2^2`]
   CBDREG3_PAIR_TRANSLATE) THEN
  ASM_REWRITE_TAC[RPOW_ONE; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [CBDREG3_SLAB_EQ_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN;
                 GENERAL_LINEAR_GROUP_MUL_ASSOC];
    CBDREG3_SLAB_EQ_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "e1" (MP_TAC o SPEC `i:reg3_lf^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "r2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]]);;

(* For z in the double coset of the Weyl element the cut-off translation by  *)
(* e(z) is self-adjoint on the class space: the function of                  *)
(* CBDREG3_PSI_INVARIANT is constant on the double coset                     *)
(* (DOUBLE_COSET_BI_INVARIANT), so is the function r |-> PAIR(v1,T_r v2)     *)
(* (the pairing is hermitian), and at the Weyl element, its own inverse,     *)
(* of determinant of idele norm 1, the two agree (CBDREG3_PAIR_TRANSLATE).   *)

let CBDREG3_COSET_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v1:reg3_ad^2^2->complex) v2 (z:reg3_lf^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        z IN group_setmul
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (right_coset
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u)
                (ring_mat2
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                  (ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))))
              (cbd_iwahori k u)
        ==>
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
                then v1(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) u
                           z)))
                else Cx(&0)) *
              cnj((v2 x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (v1 x) *
              cnj((if x IN group_carrier(general_linear_group(adele_ring k))
                       then v2(ring_matrix_mul (adele_ring k) x
                        (finite_gl_embedding k
                                (local_gl_embedding (ring_of_integers k) u
                                  z)))
                       else Cx(&0))) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL (cbdreg3_cs_vars @ [t]) GPS_CLASS_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1))
   [`v1:reg3_ad^2^2->complex`; `v2:reg3_ad^2^2->complex`] THEN
  MP_TAC(ISPECL [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_w]
    DOUBLE_COSET_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `z:reg3_lf^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL
     [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
      el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
      el 6 cbdreg3_cs_vars; `u:A->bool`; `v2:reg3_ad^2^2->complex`; t]
     CBDREG3_TRANSLATE_CONT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) [`z:reg3_lf^2^2`; cbdreg3_w] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`] CBDREG3_PAIR_IPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "he" o el 3 o CONJUNCTS) THEN
  USE_THEN "he" (MP_TAC o ISPECL
   [`(\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
          then (v2:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
                                     (local_gl_embedding (ring_of_integers k) u
                                       (z:reg3_lf^2^2))))
          else Cx(&0))`;
    `v1:reg3_ad^2^2->complex`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_w;
    `\r:reg3_lf^2^2.
      (measure_integral
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k)
                 (adele_topology k)) m) s0)
       (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
              then (v1:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) x
               (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     r)))
              else Cx(&0)) *
            cnj((v2 x)) *
            Cx(idele_norm k
                (ring_matrix_det (adele_ring k) x) rpow --md)))`;
    `z:reg3_lf^2^2`] DOUBLE_COSET_BI_INVARIANT) THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_w;
    `\r:reg3_lf^2^2.
      (measure_integral
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k)
                 (adele_topology k)) m) s0)
       (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
              then (v2:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) x
               (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     r)))
              else Cx(&0)) *
            cnj((v1 x)) *
            Cx(idele_norm k
                (ring_matrix_det (adele_ring k) x) rpow --md)))`;
    `z:reg3_lf^2^2`] DOUBLE_COSET_BI_INVARIANT) THEN
  REWRITE_TAC[] THEN
  MAP_EVERY (fun () ->
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDREG3_PSI_INVARIANT THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; el 2 cbdreg3_cs_vars;
        el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC]) [(); ()] THEN
  USE_THEN "he" (MP_TAC o ISPECL
   [`(\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
          then (v2:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     (ring_mat2
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))))))
          else Cx(&0))`;
    `v1:reg3_ad^2^2->complex`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_DET_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(MP_TAC o SPEC cbdreg3_w o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`; `v1:reg3_ad^2^2->complex`;
    `v2:reg3_ad^2^2->complex`; cbdreg3_emb_w] CBDREG3_PAIR_TRANSLATE) THEN
  ASM_REWRITE_TAC[RPOW_ONE; COMPLEX_MUL_LID]);;

(* Clause (e) for cbd_iwahori_s: it is self-adjoint on the class space.      *)

let CBDREG3_S_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v1:reg3_ad^2^2->complex) v2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==>
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (cbd_iwahori_s k u v1) x * cnj(v2 x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. v1 x * cnj((cbd_iwahori_s k u v2) x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  CBDREG3_PSI_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_S_DATA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:reg3_ix->bool` (X_CHOOSE_THEN `rs:reg3_rs`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sys")
     (CONJUNCTS_THEN2 (LABEL_TAC "rc") (LABEL_TAC "ds")))))) THEN
  SUBGOAL_THEN
   `!v:reg3_ad^2^2->complex.
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> v(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   v x)
        ==> cbd_iwahori_s k u v =
            (\x. vsum cs (\b:reg3_ix.
        (if x IN group_carrier(general_linear_group(adele_ring k))
         then v(ring_matrix_mul (adele_ring k) x
          (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) u
                   ((rs:reg3_rs) b))))
         else Cx(&0))))`
  (LABEL_TAC "sf") THENL
   [X_GEN_TAC `v:reg3_ad^2^2->complex` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:reg3_ad^2^2` THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(x:reg3_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "ds" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[cbd_iwahori_s; GSYM COMPLEX_VEC_0; VSUM_0]];
    ALL_TAC] THEN
  USE_THEN "sf" (fun th ->
    USE_THEN "r1" (fun r -> SUBST1_TAC(MATCH_MP th r))) THEN
  USE_THEN "sf" (fun th ->
    USE_THEN "r2" (fun r -> SUBST1_TAC(MATCH_MP th r))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`; `cs:reg3_ix->bool`;
    `\b:reg3_ix.
      (\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
           then (v1:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                  (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     ((rs:reg3_rs) b))))
           else Cx(&0))`;
    `v2:reg3_ad^2^2->complex`] CBDREG3_PAIR_VSUM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`; `cs:reg3_ix->bool`;
    `\b:reg3_ix.
      (\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
           then (v2:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                  (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     ((rs:reg3_rs) b))))
           else Cx(&0))`;
    `v1:reg3_ad^2^2->complex`] CBDREG3_PAIR_VSUM) THEN
  REWRITE_TAC[] THEN
  MAP_EVERY (fun sel ->
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDREG3_TRANSLATE_CONT THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; el 3 cbdreg3_cs_vars;
        el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o sel o CONJUNCT2)])
   [CONJUNCT2; CONJUNCT1] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:reg3_ix` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CBDREG3_COSET_ADJOINT THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars;
    el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "sys" (MP_TAC o SPEC `b:reg3_ix` o CONJUNCT1 o
    GEN_REWRITE_RULE I [hecke_coset_system]) THEN
  ASM_REWRITE_TAC[]);;

(* cbd_iwahori_om multiplies the pairing by the factor (idele norm of the    *)
(* determinant of e(om)) rpow md (CBDREG3_PAIR_TRANSLATE: the translation    *)
(* by e(om)^-1 undoes the one by e(om)).                                     *)

let CBDREG3_OM_ADJOINT_D = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v1:reg3_ad^2^2->complex) v2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==>
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (cbd_iwahori_om k u v1) x * cnj((cbd_iwahori_om k u v2) x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        Cx(idele_norm k
            (ring_matrix_det (adele_ring k)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))))))
           rpow md) *
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. v1 x * cnj(v2 x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  CBDREG3_PSI_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v1:reg3_ad^2^2->complex`]
    CBDREG3_OM_FUN) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `v2:reg3_ad^2^2->complex`]
    CBDREG3_OM_FUN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 6 cbdreg3_cs_vars; `u:A->bool`; `v2:reg3_ad^2^2->complex`;
    cbdreg3_om] CBDREG3_TRANSLATE_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "e1" (MP_TAC o SPEC cbdreg3_om) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`; `v1:reg3_ad^2^2->complex`;
    `(\gx. if gx IN group_carrier(general_linear_group(adele_ring k))
          then (v2:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     (ring_mat2
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_fractionate
     (adic_completion_ring (ring_of_integers k) u)
     {a | ring_regular
            (adic_completion_ring (ring_of_integers k) u) a}
     (@wq. ring_irreducible
             (adic_completion_ring (ring_of_integers k) u) wq))
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))))))
          else Cx(&0))`;
    rand(concl(BETA_CONV(mk_comb(cbdreg3_emb,cbdreg3_om))))]
   CBDREG3_PAIR_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN CBDREG3_SLAB_EQ_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (x:reg3_ad^2^2)
        (group_inv (general_linear_group(adele_ring k))
 (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     (ring_mat2
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_fractionate
     (adic_completion_ring (ring_of_integers k) u)
     {a | ring_regular
            (adic_completion_ring (ring_of_integers k) u) a}
     (@wq. ring_irreducible
             (adic_completion_ring (ring_of_integers k) u) wq))
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u))))))))
 (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     (ring_mat2
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_fractionate
     (adic_completion_ring (ring_of_integers k) u)
     {a | ring_regular
            (adic_completion_ring (ring_of_integers k) u) a}
     (@wq. ring_irreducible
             (adic_completion_ring (ring_of_integers k) u) wq))
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))))) = x /\
    ring_matrix_mul (adele_ring k) x
     (group_inv (general_linear_group(adele_ring k))
 (finite_gl_embedding k
   (local_gl_embedding (ring_of_integers k) u
     (ring_mat2
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_1(fraction_ring
     (adic_completion_ring (ring_of_integers k) u)))
   (ring_fractionate
     (adic_completion_ring (ring_of_integers k) u)
     {a | ring_regular
            (adic_completion_ring (ring_of_integers k) u) a}
     (@wq. ring_irreducible
             (adic_completion_ring (ring_of_integers k) u) wq))
   (ring_0(fraction_ring
     (adic_completion_ring (ring_of_integers k) u))))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM cbdreg3_ga_mul] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID; GROUP_MUL];
    ASM_REWRITE_TAC[]]);;

(* The factor is norm(xc(uniformizer_idele k u)) when the class space has a  *)
(* nonzero member v: the square of cbd_iwahori_om is the multiplication by   *)
(* c0 = xc(uniformizer_idele k u) (CBDREG3_OM_SQUARE), so the square of the  *)
(* factor is c0 * cnj c0 on the pairing of v with itself, which is not 0.    *)

let CBDREG3_OM_FACTOR = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        ~(v = (\gx. Cx(&0)))
        ==> idele_norm k
             (ring_matrix_det (adele_ring k)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))))))
            rpow md =
            norm(xc(uniformizer_idele k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `dd0 = idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (ring_mat2
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) u)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) u) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) u) wq))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) u)))))))
          rpow md` THEN
  SUBGOAL_THEN `&0 <= dd0` ASSUME_TAC THENL
   [EXPAND_TAC "dd0" THEN MATCH_MP_TAC RPOW_POS_LE THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
    DISCH_THEN(MP_TAC o SPEC cbdreg3_om o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`v:reg3_ad^2^2->complex`])
    GPS_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
    el 6 cbdreg3_cs_vars; `u:A->bool`; `v:reg3_ad^2^2->complex`]
   CBDREG3_OM_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
    CBDREG3_OM_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; `md:real`; el 3 cbdreg3_cs_vars;
    el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars; `u:A->bool`;
    `v:reg3_ad^2^2->complex`; `v:reg3_ad^2^2->complex`]
   CBDREG3_OM_ADJOINT_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; `md:real`; el 3 cbdreg3_cs_vars;
    el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars; `u:A->bool`;
    `cbd_iwahori_om (k:A ring) u (v:reg3_ad^2^2->complex)`;
    `cbd_iwahori_om (k:A ring) u (v:reg3_ad^2^2->complex)`]
   CBDREG3_OM_ADJOINT_D) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`] CBDREG3_PAIR_IPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    let c0 = `(xc:reg3_ad->complex) (uniformizer_idele (k:A ring) u)` in
    MP_TAC(SPEC `v:reg3_ad^2^2->complex` (el 6 cl)) THEN
    MP_TAC(ISPECL
     [c0; `v:reg3_ad^2^2->complex`; `v:reg3_ad^2^2->complex`] (el 5 cl)) THEN
    MP_TAC(ISPECL
     [c0; `v:reg3_ad^2^2->complex`;
      `\gx:reg3_ad^2^2.
         (xc:reg3_ad->complex) (uniformizer_idele (k:A ring) u) *
         (v:reg3_ad^2^2->complex) gx`] (el 5 cl)) THEN
    MP_TAC(ISPECL [c0; `v:reg3_ad^2^2->complex`] (el 2 cl))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `pp0 =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (v:reg3_ad^2^2->complex) x * cnj(v x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))` THEN
  ABBREV_TAC
   `yy0 =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. ((v:reg3_ad^2^2->complex) x) *
              cnj((xc(uniformizer_idele k u) * v x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`
  THEN
  ABBREV_TAC
   `xx0 =
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (xc(uniformizer_idele k u) *
          (v:reg3_ad^2^2->complex) x) *
              cnj((xc(uniformizer_idele k u) * v x)) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`
  THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx dd0 * Cx dd0 =
    (xc:reg3_ad->complex) (uniformizer_idele (k:A ring) u) *
    cnj(xc(uniformizer_idele k u))`
  MP_TAC THENL
   [MATCH_MP_TAC(COMPLEX_FIELD
     `!x y p. x = a * a * p /\ x = c * y /\ y = d * p /\ ~(p = Cx(&0))
              ==> a * a = c * d`) THEN
    MAP_EVERY EXISTS_TAC [`xx0:complex`; `yy0:complex`; `pp0:complex`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_MUL; GSYM CX_POW; CX_INJ] THEN
  REWRITE_TAC[GSYM REAL_POW_2; GSYM REAL_EQ_SQUARE_ABS] THEN
  UNDISCH_TAC `&0 <= dd0` THEN
  MP_TAC(ISPEC `(xc:reg3_ad->complex) (uniformizer_idele (k:A ring) u)`
    NORM_POS_LE) THEN
  REAL_ARITH_TAC);;

(* Clause (e) for cbd_iwahori_om: it multiplies the pairing on the class     *)
(* space by norm(xc(uniformizer_idele k u)).                                 *)

let CBDREG3_OM_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v1:reg3_ad^2^2->complex) v2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==>
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. (cbd_iwahori_om k u v1) x * cnj((cbd_iwahori_om k u v2) x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md))) =
        Cx(norm(xc(uniformizer_idele k u))) *
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. v1 x * cnj(v2 x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
    el 2 cbdreg3_cs_vars; `md:real`; el 3 cbdreg3_cs_vars;
    el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars; `u:A->bool`;
    `v1:reg3_ad^2^2->complex`; `v2:reg3_ad^2^2->complex`]
   CBDREG3_OM_ADJOINT_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `v1 = (\gx:reg3_ad^2^2. Cx(&0))` THENL
   [MP_TAC(ISPECL (cbdreg3_cs_vars @ [`v2:reg3_ad^2^2->complex`])
      GPS_CLASS_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
      `xc:reg3_ad->complex`; `md:real`] CBDREG3_PAIR_IPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `v2:reg3_ad^2^2->complex` o el 7 o CONJUNCTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO]);
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDREG3_OM_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars;
      el 4 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars;
      `v1:reg3_ad^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* REG_IWAHORI_EIGENVALUES, second clause: the test function with the        *)
(* regular function of exponent n at u acts as the n-th power of             *)
(* cbd_iwahori_u after the one with the indicator of the Iwahori group.      *)
(* ========================================================================= *)

(* CBDREG3_UNIT_FACT_AT with the factor made explicit (the same proof): two  *)
(* unit factorizations with the same archimedean factor and the same         *)
(* components away from u have the same factor.                              *)

let CBDREG3_UNIT_FACT_AT_EXPLICIT = prove
 (`!(k:A ring) s' (u:A->bool) f fa fb fs (y:reg3_ad^2^2).
        number_field k /\ FINITE s' /\ u IN s' /\
        (!q. q IN s'
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa fb fs /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> !y1. y1 IN group_carrier(general_linear_group(adele_ring k)) /\
                 ring_matrix_map FST y1 = ring_matrix_map FST y /\
                 (!q. prime_ideal (ring_of_integers k) q /\
                      ~(q = {ring_0 k}) /\ ~(q = u)
                      ==> ring_matrix_map (\x. x q)
                            (ring_matrix_map SND y1) =
                          ring_matrix_map (\x. x q)
                            (ring_matrix_map SND y))
                 ==> f y1 =
                     fs u (ring_matrix_map (\x. x u)
                            (ring_matrix_map SND y1)) *
                     (if !q. prime_ideal (ring_of_integers k) q /\
                             ~(q = {ring_0 k}) /\ ~(q IN s')
                             ==> ring_matrix_map (\x. x q)
                                   (ring_matrix_map SND y) IN
                                 local_integral_set k q
                      then fa(ring_matrix_map FST y) *
                           cproduct (s' DELETE u)
                            (\q. fs q (ring_matrix_map (\x. x q)
                                        (ring_matrix_map SND y)))
                      else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP STA_UNIT_FACT) ASSUME_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "f4") (CONJUNCTS_THEN2 (LABEL_TAC "f5")
      (LABEL_TAC "f6"))))) THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s')
        ==> ring_matrix_map (\x. x q)
              (ring_matrix_map SND (y:reg3_ad^2^2)) IN
            local_integral_set (k:A ring) q`
  THEN ASM_REWRITE_TAC[] THENL
   [X_GEN_TAC `y1:reg3_ad^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ag"))) THEN
    USE_THEN "f6" (MP_TAC o SPEC `y1:reg3_ad^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "f4" (MP_TAC o SPEC `ring_matrix_map SND (y1:reg3_ad^2^2)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(q:A->bool = u)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "ag" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
             (ring_matrix_map (\x. x q)
               (ring_matrix_map SND (y1:reg3_ad^2^2)))`;
      `s':(A->bool)->bool`; `u:A->bool`] CPRODUCT_DELETE_GEN) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `cproduct (s' DELETE u)
        (\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
               (ring_matrix_map (\x. x q)
                 (ring_matrix_map SND (y1:reg3_ad^2^2)))) =
      cproduct (s' DELETE u)
        (\q. fs q
               (ring_matrix_map (\x. x q)
                 (ring_matrix_map SND (y:reg3_ad^2^2))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      USE_THEN "pr" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "ag" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(q0:A->bool = u)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  X_GEN_TAC `y1:reg3_ad^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ag"))) THEN
  USE_THEN "f6" (MP_TAC o SPEC `y1:reg3_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  USE_THEN "f5" MATCH_MP_TAC THEN EXISTS_TAC `q0:A->bool` THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  USE_THEN "ag" (MP_TAC o SPEC `q0:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The diagonal element diag(p^n,1) at u as a term, and a finite coset       *)
(* system of its double coset with members in GL2 of the completed field.    *)

let cbdreg3_diag = snd(strip_abs
 `\(k:A ring) (u:A->bool) (n:num).
     (ring_mat2
       (ring_pow (fraction_ring
         (adic_completion_ring (ring_of_integers k) u))
         (ring_fractionate
           (adic_completion_ring (ring_of_integers k) u)
           {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) u) a}
           (@wq. ring_irreducible
                   (adic_completion_ring (ring_of_integers k) u) wq))
         n)
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_0(fraction_ring
         (adic_completion_ring (ring_of_integers k) u)))
       (ring_1(fraction_ring
         (adic_completion_ring (ring_of_integers k) u))))`);;

let CBDREG3_DIAG_DATA = prove
 (`!(k:A ring) (u:A->bool) n.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> (ring_mat2
              (ring_pow (fraction_ring
                (adic_completion_ring (ring_of_integers k) u))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) u)
                  {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a}
                  (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers k) u) wq))
                n)
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))
              (ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) u)))) IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) u))) /\
            ?(cs:reg3_ix->bool) (ts:reg3_rs).
              FINITE cs /\
              hecke_coset_system
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u)))
                (cbd_iwahori k u)
        (ring_mat2
          (ring_pow (fraction_ring
            (adic_completion_ring (ring_of_integers k) u))
            (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq))
            n)
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_1(fraction_ring
            (adic_completion_ring (ring_of_integers k) u))))
                cs ts /\
              (!i. i IN cs
                   ==> ts i IN
                       group_carrier(general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDREG3_PLACE_TAC THEN
  GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL cbdreg3_place_terms GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "el" (el 2 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_place_terms; el 3 cbdreg3_place_terms; `n:num`]
   RING_RESIDUE_SYSTEM_POW_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:reg3_ix->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `cs:reg3_ix->bool` THEN
  EXISTS_TAC
   `\b:reg3_ix.
       ring_mat2
        (ring_pow (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))
          (ring_fractionate
            (adic_completion_ring (ring_of_integers k) u)
            {a | ring_regular
                   (adic_completion_ring (ring_of_integers k) u) a}
            (@wq. ring_irreducible
                    (adic_completion_ring (ring_of_integers k) u) wq)) n)
        ((ring_fractionate
           (adic_completion_ring (ring_of_integers k) u)
           {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) u) a}) b)
        (ring_0 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
        (ring_1 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
     :reg3_lf^2^2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE];
    MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
     (ISPECL (cbdreg3_place_terms @ [`n:num`; `cs:reg3_ix->bool`])
       GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:reg3_ix` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "el" MATCH_MP_TAC THEN ASM SET_TAC[]]);;

(* The test function with the regular function of exponent n at u is the    *)
(* sum of the left translates of the one with the indicator of the Iwahori   *)
(* group by the inverses of a coset system of the double coset of            *)
(* diag(p^n,1) (HECKE_COSET_SYSTEM_INDICATOR_SUM).                           *)

let CBDREG3_TEST_FN_POWER = prove
 (`!(k:A ring) chis lev s' (u:A->bool) f fa fb fs c n f' fb'
    (cs:K->bool) (ts:K->reg3_lf^2^2) (y:reg3_ad^2^2).
        number_field k /\ u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        is_unit_factorization k s' f' fa fb'
         (\q. if q = u then (\x. c * cbd_regular_iwahori k u n x)
              else fs q) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE cs /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
        (ring_mat2
          (ring_pow (fraction_ring
            (adic_completion_ring (ring_of_integers k) u))
            (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq))
            n)
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_1(fraction_ring
            (adic_completion_ring (ring_of_integers k) u))))
          cs ts /\
        (!i. i IN cs
             ==> ts i IN
                 group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))))
        ==> f' y =
            vsum cs
             (\i. f(ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k))
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u (ts i)))) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP CBDREG3_TEST_FN_FACTS th)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:A->bool` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `y:reg3_ad^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "e1" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `n:num`] CBDREG3_DIAG_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_REGULAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `u:A->bool`;
    `f':reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb':reg3_fa^2^2->complex`;
    `\q:A->bool. if q = u then (\x. c * cbd_regular_iwahori (k:A ring) u n x)
                 else (fs:(A->bool)->reg3_lf^2^2->complex) q`;
    `y:reg3_ad^2^2`] CBDREG3_UNIT_FACT_AT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:reg3_ad^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `cproduct (s' DELETE u)
     (\q. (if q = u then (\x. c * cbd_regular_iwahori (k:A ring) u n x)
           else (fs:(A->bool)->reg3_lf^2^2->complex) q)
          (ring_matrix_map (\x. x q)
            (ring_matrix_map SND (y:reg3_ad^2^2)))) =
    cproduct (s' DELETE u)
     (\q. fs q (ring_matrix_map (\x. x q) (ring_matrix_map SND y)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = if !q. prime_ideal (ring_of_integers (k:A ring)) q /\
                ~(q = {ring_0 k}) /\ ~(q IN s')
                ==> ring_matrix_map (\x. x q)
                      (ring_matrix_map SND (y:reg3_ad^2^2)) IN
                    local_integral_set k q
         then (fa:((A->complex)->complex)^2^2->complex)
                (ring_matrix_map FST y) *
              cproduct (s' DELETE u)
               (\q. (fs:(A->bool)->reg3_lf^2^2->complex) q
                      (ring_matrix_map (\x. x q) (ring_matrix_map SND y)))
         else Cx(&0)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `y:reg3_ad^2^2`] CBDREG3_UNIT_FACT_AT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "at") THEN
  REWRITE_TAC[cbd_regular_iwahori] THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; `cbd_iwahori (k:A ring) u`; cbdreg3_diag; `cs:K->bool`;
    `ts:K->reg3_lf^2^2`;
    `ring_matrix_map (\x:reg3_fa. x (u:A->bool))
       (ring_matrix_map SND (y:reg3_ad^2^2))`]
   HECKE_COSET_SYSTEM_INDICATOR_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ts:K->reg3_lf^2^2) i IN
    group_carrier(general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "e1" (MP_TAC o SPEC `(ts:K->reg3_lf^2^2) i`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `y:reg3_ad^2^2`;
    `group_inv
      (general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))
      ((ts:K->reg3_lf^2^2) i)`]
   STA_EMBED_MUL_COMPONENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "c2"))) THEN
  USE_THEN "at" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring))
     (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) u
         (group_inv
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers k) u)))
       ((ts:K->reg3_lf^2^2) i))))
     (y:reg3_ad^2^2)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c2" (MP_TAC o SPEC `u:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ; STA_GL_MUL]);;

(* Hence conv_op of the test function with the regular function of exponent  *)
(* n at u is the sum of the right translates of conv_op of the other one by  *)
(* the coset system.                                                         *)

let CBDREG3_CONV_POWER = prove
 (`!(k:A ring) chis lev s' (u:A->bool) f fa fb fs c n f' fb'
    (cs:K->bool) (ts:K->reg3_lf^2^2) (v:reg3_ad^2^2->complex) gx.
        number_field k /\ u IN s' /\
        (cbd_pure_test_fn k chis lev s' f /\
         is_unit_factorization k s' f fa fb fs) /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        is_unit_factorization k s' f' fa fb'
         (\q. if q = u then (\x. c * cbd_regular_iwahori k u n x)
              else fs q) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        FINITE cs /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
        (ring_mat2
          (ring_pow (fraction_ring
            (adic_completion_ring (ring_of_integers k) u))
            (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq))
            n)
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_1(fraction_ring
            (adic_completion_ring (ring_of_integers k) u))))
          cs ts /\
        (!i. i IN cs
             ==> ts i IN
                 group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))))
        ==> conv_op k f' v gx =
            vsum cs
             (\i. conv_op k f v
                   (ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u (ts i)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP CBDREG3_TEST_FN_FACTS th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(LABEL_TAC "e1" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!i. i IN cs
        ==> (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) u
                ((ts:K->reg3_lf^2^2) i))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_mul (adele_ring (k:A ring)) (gx:reg3_ad^2^2)
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) u
                  ((ts:K->reg3_lf^2^2) i))) IN
            group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "eg") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ts:K->reg3_lf^2^2) i IN
      group_carrier(general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum cs
     (\i:K.
        measure_integral
         (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                                         (adele_topology k)) m)
         (\x. (v:reg3_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx x) *
              f(ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k))
                   (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) u
                       ((ts:K->reg3_lf^2^2) i)))) x)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "eg" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[conv_op; right_convolution; cbdreg3_ga_mul] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `(finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           ((ts:K->reg3_lf^2^2) i))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution; cbdreg3_ga_mul] THEN
  MP_TAC(ISPECL
   [cbdreg3_haar;
    `\(i:K) (x:reg3_ad^2^2).
        (v:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) gx x) *
        (f:reg3_ad^2^2->complex)
         (ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring k))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) u
                 ((ts:K->reg3_lf^2^2) i)))) x)`;
    `cs:K->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "eg" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:reg3_ad^2^2->complex`; `f:reg3_ad^2^2->complex`;
      `gx:reg3_ad^2^2`;
      `(finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) u
           ((ts:K->reg3_lf^2^2) i))):reg3_ad^2^2`]
     CBDREG3_CONV_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP STA_HAAR_CARRIER th]) THEN
  X_GEN_TAC `y:reg3_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chis:((A->real)->complex^2^2->complex)->bool`;
    `lev:reg3_ad^2^2->bool`; `s':(A->bool)->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
    `fb:reg3_fa^2^2->complex`; `fs:(A->bool)->reg3_lf^2^2->complex`;
    `c:complex`; `n:num`; `f':reg3_ad^2^2->complex`;
    `fb':reg3_fa^2^2->complex`; `cs:K->bool`; `ts:K->reg3_lf^2^2`;
    `y:reg3_ad^2^2`] CBDREG3_TEST_FN_POWER) THEN
  ASM_REWRITE_TAC[]);;

(* The action of the regular function of exponent n on a right invariant     *)
(* function is the sum of the right translates by a coset system; and        *)
(* cbd_iwahori_u is the action of the regular function of exponent 1 (the    *)
(* product of the indicators of the Weyl element and of the normalizing      *)
(* element: GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER).                         *)

let CBDREG3_DIAG_ACTION = prove
 (`!(k:A ring) (u:A->bool) n (cs:K->bool) (ts:K->reg3_lf^2^2)
    (w:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        FINITE cs /\
        hecke_coset_system
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers k) u)))
          (cbd_iwahori k u)
        (ring_mat2
          (ring_pow (fraction_ring
            (adic_completion_ring (ring_of_integers k) u))
            (ring_fractionate
              (adic_completion_ring (ring_of_integers k) u)
              {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) u) a}
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq))
            n)
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_0(fraction_ring
            (adic_completion_ring (ring_of_integers k) u)))
          (ring_1(fraction_ring
            (adic_completion_ring (ring_of_integers k) u))))
          cs ts /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> w(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   w x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> hecke_convolution
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (cbd_regular_iwahori k u n)
              (\z. w(ring_matrix_mul (adele_ring k) gx
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            (group_inv
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring
                    (ring_of_integers k) u))) z)))))
             (group_id (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) u)))) =
            vsum cs
             (\i. w(ring_matrix_mul (adele_ring k) gx
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u (ts i)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_regular_iwahori] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `n:num`] CBDREG3_DIAG_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_diag; `cs:K->bool`; `ts:K->reg3_lf^2^2`;
    `w:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] HECKE_ACTION_INDICATOR) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL]);;

let CBDREG3_U_ACTION = prove
 (`!(k:A ring) (u:A->bool) (w:reg3_ad^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> w(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   w x) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_iwahori_u k u w gx =
            hecke_convolution
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u)))
              (cbd_iwahori k u) complex_ring
              (cbd_regular_iwahori k u 1)
              (\z. w(ring_matrix_mul (adele_ring k) gx
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            (group_inv
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring
                    (ring_of_integers k) u))) z)))))
             (group_id (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) u))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_iwahori_u] THEN
  CBDREG3_PLACE_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `w:reg3_ad^2^2->complex`]
    CBDREG3_OM_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `cbd_iwahori_om (k:A ring) u w`;
    `gx:reg3_ad^2^2`] CBDREG3_S_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `0`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_WEYL_HECKE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    cbdreg3_ew; cbdreg3_eom; `w:reg3_ad^2^2->complex`;
    `cbd_iwahori_om (k:A ring) u w`; `gx:reg3_ad^2^2`]
   HECKE_ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDREG3_OM_ACTION THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL (cbdreg3_place_terms @ [`complex_ring`])
     GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[cbd_regular_iwahori] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [el 1 cbdreg3_place_terms; cbdreg3_pi]
    GL2_IWAHORI_DIAG_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; SIMP_TAC[]]);;

(* The n-th power of cbd_iwahori_u on a right invariant function that        *)
(* vanishes off GL2 of the adeles is the action of the regular function of   *)
(* exponent n (GL2_IWAHORI_HECKE_INDICATOR_DIAG_MUL).                        *)

let CBDREG3_ITER_ACTION = prove
 (`!(k:A ring) (u:A->bool) (w:reg3_ad^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN cbd_iwahori k u
               ==> w(ring_matrix_mul (adele_ring k) x
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) u y))) =
                   w x) /\
        (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
              ==> w gx = Cx(&0))
        ==> !n. ITER n (cbd_iwahori_u k u) w =
                (\gx.
            if gx IN group_carrier(general_linear_group(adele_ring k))
            then hecke_convolution
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) u)))
                   (cbd_iwahori k u) complex_ring
                   (cbd_regular_iwahori k u n)
                   (\z. w(ring_matrix_mul (adele_ring k) gx
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            (group_inv
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring
                    (ring_of_integers k) u))) z)))))
                  (group_id
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))))
            else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rinv")
      (LABEL_TAC "off"))))) THEN
  CBDREG3_PLACE_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `1`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `gx:reg3_ad^2^2` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ALL_TAC; USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[cbd_regular_iwahori] THEN
    MP_TAC(ISPECL [el 1 cbdreg3_place_terms; cbdreg3_pi]
      GL2_IWAHORI_DIAG_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
      `w:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] HECKE_ACTION_ID) THEN
    ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "rinv" ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `n:num`] CBDREG3_IWAHORI_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `wn = \gx.
      if gx IN group_carrier(general_linear_group(adele_ring k))
      then hecke_convolution
             (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) u)))
             (cbd_iwahori k u) complex_ring
             (cbd_regular_iwahori k u n)
             (\z. (w:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) gx
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u
            (group_inv
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring
                    (ring_of_integers k) u))) z)))))
            (group_id
        (general_linear_group
          (fraction_ring
            (adic_completion_ring (ring_of_integers k) u))))
      else Cx(&0)` THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN cbd_iwahori k u
           ==> (wn:reg3_ad^2^2->complex)(ring_matrix_mul (adele_ring k) x
                 (finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) u y))) =
               (wn:reg3_ad^2^2->complex) x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:reg3_ad^2^2`; `y:reg3_lf^2^2`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:reg3_lf^2^2) IN
      group_carrier(general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers k) u)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (x:reg3_ad^2^2)
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) u (y:reg3_lf^2^2))) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
      ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
      ALL_TAC] THEN
    CBDREG3_UNABBREV_TAC "wn" THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
      `cbd_regular_iwahori (k:A ring) u n`; `w:reg3_ad^2^2->complex`;
      `x:reg3_ad^2^2`; `y:reg3_lf^2^2`] HECKE_ACTION_RIGHT_INVARIANT) THEN
    ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "rinv" ACCEPT_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `gx:reg3_ad^2^2` THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[cbd_iwahori_u; cbd_iwahori_s]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `wn:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`]
   CBDREG3_U_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [cbdreg3_gu; cbdreg3_ga; `cbd_iwahori (k:A ring) u`; cbdreg3_emb;
    `cbd_regular_iwahori (k:A ring) u 1`;
    `cbd_regular_iwahori (k:A ring) u n`; `w:reg3_ad^2^2->complex`;
    `wn:reg3_ad^2^2->complex`; `gx:reg3_ad^2^2`] HECKE_ACTION_COMPOSE) THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STA_GL_MUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:reg3_ad^2^2` THEN DISCH_TAC THEN
    CBDREG3_UNABBREV_TAC "wn" THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[cbd_regular_iwahori; ARITH_RULE `SUC n = 1 + n`] THEN
  MP_TAC(REWRITE_RULE[GSYM cbd_iwahori]
   (ISPECL (cbdreg3_place_terms @ [`complex_ring`; `1`; `n:num`])
     GL2_IWAHORI_HECKE_INDICATOR_DIAG_MUL)) THEN
  ASM_REWRITE_TAC[]);;

(* The second clause of REG_IWAHORI_EIGENVALUES on the class space.          *)

let CBDREG3_POWER_CLASS = prove
 (`!(k:A ring) s0 xc lev s tb (u:A->bool) n s' c f fa fb fs f' fb'
    (v:reg3_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\ u IN s /\
        cbd_iwahori_at k u lev /\ u IN s' /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s' f /\
        is_unit_factorization k s' f fa fb fs /\
        fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s' f' /\
        is_unit_factorization k s' f' fa fb'
         (\q. if q = u then (\x. c * cbd_regular_iwahori k u n x)
              else fs q) /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k f' v = ITER n (cbd_iwahori_u k u) (conv_op k f v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
    CBDREG3_MEMBER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:reg3_ad^2^2->bool`;
    `s':(A->bool)->bool`; `f:reg3_ad^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `fb:reg3_fa^2^2->complex`;
    `fs:(A->bool)->reg3_lf^2^2->complex`] CBDREG3_TEST_FN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`;
    `f:reg3_ad^2^2->complex`; `v:reg3_ad^2^2->complex`]
   CBDREG3_CONV_OP_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "crinv") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`;
    `conv_op (k:A ring) f (v:reg3_ad^2^2->complex)`]
   CBDREG3_ITER_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[conv_op];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `gx:reg3_ad^2^2` THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[conv_op]] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `n:num`] CBDREG3_DIAG_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:reg3_ix->bool` (X_CHOOSE_THEN `ts:reg3_rs`
    STRIP_ASSUME_TAC) o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `n:num`; `cs:reg3_ix->bool`; `ts:reg3_rs`;
    `conv_op (k:A ring) f (v:reg3_ad^2^2->complex)`; `gx:reg3_ad^2^2`]
   CBDREG3_DIAG_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "crinv" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:reg3_ad^2^2->bool`;
    `s':(A->bool)->bool`; `u:A->bool`; `f:reg3_ad^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `fb:reg3_fa^2^2->complex`;
    `fs:(A->bool)->reg3_lf^2^2->complex`; `c:complex`; `n:num`;
    `f':reg3_ad^2^2->complex`; `fb':reg3_fa^2^2->complex`;
    `cs:reg3_ix->bool`; `ts:reg3_rs`; `v:reg3_ad^2^2->complex`;
    `gx:reg3_ad^2^2`] CBDREG3_CONV_POWER) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* REG_IWAHORI_EIGENVALUES, third clause: the location of the eigenvalues of *)
(* cbd_iwahori_u = cbd_iwahori_s o cbd_iwahori_om on a class space. First    *)
(* the arithmetic: nv = <v,v>, na = <Om v,Om v>, xx = <S Om v,S Om v>,       *)
(* tt = <S Om v,Om v>, cz = <Om v,v> for an eigenvector v, S Om v = lam v.   *)
(* ========================================================================= *)

let CBDREG3_EIGEN_REAL = prove
 (`!qn tr a b.
        &1 <= qn /\
        b = (qn - &1) * tr + qn * a /\
        &0 <= b + tr + tr + a /\
        &0 <= b - qn * tr - qn * tr + qn pow 2 * a
        ==> a <= b /\ b <= qn pow 2 * a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= (qn + &1) * (tr + a) /\ &0 <= (qn + &1) * (qn * a - tr)`
  MP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < qn + &1` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= qn` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= (qn - &1) * (tr + a) /\ &0 <= (qn - &1) * (qn * a - tr)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 <= qn` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `b = (qn - &1) * tr + qn * a` THEN REAL_ARITH_TAC);;

let CBDREG3_EIGEN_ARITH = prove
 (`!qn c0 lam nv na xx tt cz.
        &1 <= qn /\ ~(c0 = Cx(&0)) /\
        real nv /\ cnj tt = tt /\ &0 <= Re nv /\ ~(nv = Cx(&0)) /\
        na = Cx(norm c0) * nv /\
        xx = (lam * cnj lam) * nv /\
        xx = Cx(qn - &1) * tt + Cx qn * na /\
        tt = lam * cnj cz /\
        cnj c0 * cz = Cx(norm c0) * cnj cz /\
        real(xx + tt + tt + na) /\ &0 <= Re(xx + tt + tt + na) /\
        real(xx - Cx qn * tt - Cx qn * tt + Cx(qn pow 2) * na) /\
        &0 <= Re(xx - Cx qn * tt - Cx qn * tt + Cx(qn pow 2) * na)
        ==> norm c0 <= norm lam pow 2 /\
            norm lam pow 2 <= qn pow 2 * norm c0 /\
            (norm lam pow 2 = qn * norm c0 \/
             real(lam pow 2 / c0) /\ &0 <= Re(lam pow 2 / c0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[GSYM REAL_CNJ] THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL] THEN SPEC_TAC(`Re nv`,`r:real`) THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [REAL] THEN SPEC_TAC(`Re tt`,`tr:real`) THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[RE_CX; CX_INJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_MUL; GSYM CX_ADD;
              GSYM CX_SUB; REAL_CX; RE_CX; CX_INJ] THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 <= r` THEN UNDISCH_TAC `~(r = &0)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun eq ->
    DISCH_THEN(LABEL_TAC "tc") THEN DISCH_THEN(LABEL_TAC "ha") THEN
    DISCH_THEN(fun i1 -> DISCH_THEN(fun i2 ->
      LABEL_TAC "eq" eq THEN
      MP_TAC(MATCH_MP CBDREG3_EIGEN_REAL
       (CONJ (ASSUME `&1 <= qn`) (CONJ eq (CONJ i1 i2))))))) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP REAL_LE_RMUL_EQ th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(Cx(norm(lam:complex) pow 2) - Cx qn * Cx(norm(c0:complex))) *
    (Cx(norm c0) * lam - c0 * cnj lam) * Cx r = Cx(&0)`
  MP_TAC THENL
   [USE_THEN "ha" (MP_TAC o REWRITE_RULE[CNJ_MUL; CNJ_CNJ; CNJ_CX] o
      AP_TERM `cnj`) THEN
    USE_THEN "tc" (MP_TAC o REWRITE_RULE[CNJ_MUL; CNJ_CNJ; CNJ_CX] o
      AP_TERM `cnj`) THEN
    USE_THEN "tc" MP_TAC THEN
    USE_THEN "eq" (MP_TAC o REWRITE_RULE[CX_ADD; CX_SUB; CX_MUL] o
      AP_TERM `Cx`) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; COMPLEX_SUB_0] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM CX_MUL; CX_INJ];
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `(lam:complex) pow 2 / c0 = Cx(norm lam pow 2 / norm c0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV; CX_POW] THEN
    MP_TAC(SPEC `lam:complex` COMPLEX_MUL_CNJ) THEN
    SUBGOAL_THEN `~(Cx(norm(c0:complex)) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
    UNDISCH_TAC `~(c0 = Cx(&0))` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[REAL_CX; RE_CX] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2; NORM_POS_LE]]);;

(* The abstract statement: a space wsp of functions with a pairing pr that   *)
(* is linear in the first argument, hermitian and definite, two operators    *)
(* sop, omop on wsp with sop sop = (qn - 1) sop + qn, omop omop = c0, sop    *)
(* self-adjoint and omop an isometry up to the factor norm c0.               *)

new_type_abbrev("reg3_fn",`:B->complex`);;
new_type_abbrev("reg3_op",`:(B->complex)->B->complex`);;

let cbdreg3_av = `(omop:reg3_op) (v:reg3_fn)`
and cbdreg3_sa = `(sop:reg3_op) ((omop:reg3_op) (v:reg3_fn))`
and cbdreg3_lv = `\x:B. lam * (v:reg3_fn) x`
and cbdreg3_cv = `\x:B. c0 * (v:reg3_fn) x`
and cbdreg3_e1 =
 `\x:B. Cx(&1) * (sop:reg3_op) ((omop:reg3_op) (v:reg3_fn)) x +
        Cx(&1) * omop v x`
and cbdreg3_e2 =
 `\x:B. Cx(&1) * (sop:reg3_op) ((omop:reg3_op) (v:reg3_fn)) x +
        Cx(--qn) * omop v x`;;

let cbdreg3_pr a b =
  mk_comb(mk_comb(`pr:reg3_fn->reg3_fn->complex`,a),b);;

let cbdreg3_nv = cbdreg3_pr `v:reg3_fn` `v:reg3_fn`
and cbdreg3_na = cbdreg3_pr cbdreg3_av cbdreg3_av
and cbdreg3_xx = cbdreg3_pr cbdreg3_sa cbdreg3_sa
and cbdreg3_tt = cbdreg3_pr cbdreg3_sa cbdreg3_av
and cbdreg3_cc = cbdreg3_pr cbdreg3_av `v:reg3_fn`;;

let cbdreg3_y1 = subst
 [cbdreg3_xx,`xx:complex`; cbdreg3_tt,`tt:complex`; cbdreg3_na,`na:complex`]
 `xx + tt + tt + (na:complex)`
and cbdreg3_y2 = subst
 [cbdreg3_xx,`xx:complex`; cbdreg3_tt,`tt:complex`; cbdreg3_na,`na:complex`]
 `xx - Cx qn * tt - Cx qn * tt + Cx(qn pow 2) * (na:complex)`;;

let CBDREG3_USE_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

let CBDREG3_EIGEN_ABSTRACT = prove
 (`!(wsp:(B->complex)->bool) pr sop omop qn c0 lam v.
        (!a b z1 z2. a IN wsp /\ b IN wsp
                     ==> (\x. z1 * a x + z2 * b x) IN wsp) /\
        (!a b c z1 z2.
            a IN wsp /\ b IN wsp /\ c IN wsp
            ==> pr (\x. z1 * a x + z2 * b x) c = z1 * pr a c + z2 * pr b c) /\
        (!a b. a IN wsp /\ b IN wsp ==> pr b a = cnj(pr a b)) /\
        (!a. a IN wsp
             ==> real(pr a a) /\ &0 <= Re(pr a a) /\
                 (pr a a = Cx(&0) ==> a = (\x. Cx(&0)))) /\
        (!a. a IN wsp ==> sop a IN wsp /\ omop a IN wsp) /\
        (!a. a IN wsp
             ==> sop (sop a) =
                 (\x. Cx(qn - &1) * sop a x + Cx qn * a x) /\
                 omop (omop a) = (\x. c0 * a x)) /\
        (!a b. a IN wsp /\ b IN wsp
               ==> pr (sop a) b = pr a (sop b) /\
                   pr (omop a) (omop b) = Cx(norm c0) * pr a b) /\
        &1 <= qn /\ ~(c0 = Cx(&0)) /\
        v IN wsp /\ ~(v = (\x. Cx(&0))) /\
        sop (omop v) = (\x. lam * v x)
        ==> norm c0 <= norm lam pow 2 /\
            norm lam pow 2 <= qn pow 2 * norm c0 /\
            (norm lam pow 2 = qn * norm c0 \/
             real(lam pow 2 / c0) /\ &0 <= Re(lam pow 2 / c0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2
   (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "he") (CONJUNCTS_THEN2
    (LABEL_TAC "df") (CONJUNCTS_THEN2 (LABEL_TAC "st") (CONJUNCTS_THEN2
     (LABEL_TAC "sq") (CONJUNCTS_THEN2 (LABEL_TAC "ad") (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig" o SYM)))))))))))) THEN
  CBDREG3_USE_TAC "st" [`v:B->complex`] THEN STRIP_TAC THEN
  CBDREG3_USE_TAC "st" [`(omop:(B->complex)->B->complex) v`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\x:B. lam * (v:B->complex) x) IN wsp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "l1" (fun th -> LABEL_TAC "l1s"
   (GENL [`a:B->complex`; `c:B->complex`; `z:complex`]
     (REWRITE_RULE[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]
       (SPECL [`a:B->complex`; `a:B->complex`; `c:B->complex`; `z:complex`;
               `Cx(&0)`] th)))) THEN
  CBDREG3_USE_TAC "sq" [`v:reg3_fn`] THEN
  DISCH_THEN(LABEL_TAC "oo" o CONJUNCT2) THEN
  SUBGOAL_THEN `(\x:B. c0 * (v:reg3_fn) x) IN wsp` ASSUME_TAC THENL
   [USE_THEN "oo" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CBDREG3_USE_TAC "cl" [cbdreg3_sa; cbdreg3_av; `Cx(&1)`; `Cx(&1)`] THEN
  DISCH_TAC THEN
  CBDREG3_USE_TAC "cl" [cbdreg3_sa; cbdreg3_av; `Cx(&1)`; `Cx(--qn)`] THEN
  DISCH_TAC THEN
  CBDREG3_USE_TAC "df" [`v:reg3_fn`] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  CBDREG3_USE_TAC "df" [cbdreg3_av] THEN
  DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE I [REAL_CNJ] o CONJUNCT1) THEN
  CBDREG3_USE_TAC "df" [cbdreg3_sa] THEN
  DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE I [REAL_CNJ] o CONJUNCT1) THEN
  CBDREG3_USE_TAC "ad" [cbdreg3_av; cbdreg3_av] THEN
  DISCH_THEN(fun t1 ->
    CBDREG3_USE_TAC "he" [cbdreg3_sa; cbdreg3_av] THEN
    DISCH_THEN(fun t2 ->
      ASSUME_TAC(SYM(CONJUNCT1 t1)) THEN
      ASSUME_TAC(TRANS (SYM t2) (SYM(CONJUNCT1 t1))))) THEN
  MAP_EVERY (fun (lab,e,z2,fin) ->
    CBDREG3_USE_TAC "df" [e] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                         ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    SUBGOAL_THEN
     (mk_eq(mk_comb(mk_comb(`pr:reg3_fn->reg3_fn->complex`,e),e),fin))
    (LABEL_TAC lab) THENL
     [CBDREG3_USE_TAC "l1" [cbdreg3_sa; cbdreg3_av; e; `Cx(&1)`; z2] THEN
      DISCH_THEN SUBST1_TAC THEN
      CBDREG3_USE_TAC "he" [e; cbdreg3_sa] THEN DISCH_THEN SUBST1_TAC THEN
      CBDREG3_USE_TAC "he" [e; cbdreg3_av] THEN DISCH_THEN SUBST1_TAC THEN
      CBDREG3_USE_TAC "l1"
       [cbdreg3_sa; cbdreg3_av; cbdreg3_sa; `Cx(&1)`; z2] THEN
      DISCH_THEN SUBST1_TAC THEN
      CBDREG3_USE_TAC "l1"
       [cbdreg3_sa; cbdreg3_av; cbdreg3_av; `Cx(&1)`; z2] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_CNJ] THEN
      REWRITE_TAC[CX_NEG; CX_POW] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC])
   ["y1",cbdreg3_e1,`Cx(&1)`,cbdreg3_y1;
    "y2",cbdreg3_e2,`Cx(--qn)`,cbdreg3_y2] THEN
  MATCH_MP_TAC CBDREG3_EIGEN_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [cbdreg3_nv; cbdreg3_na; cbdreg3_xx; cbdreg3_tt; cbdreg3_cc] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    CBDREG3_USE_TAC "ad" [`v:reg3_fn`; `v:reg3_fn`] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    USE_THEN "eig" (SUBST1_TAC o SYM) THEN
    CBDREG3_USE_TAC "l1s" [`v:reg3_fn`; cbdreg3_lv; `lam:complex`] THEN
    DISCH_THEN SUBST1_TAC THEN
    CBDREG3_USE_TAC "he" [cbdreg3_lv; `v:reg3_fn`] THEN
    DISCH_THEN SUBST1_TAC THEN
    CBDREG3_USE_TAC "l1s" [`v:reg3_fn`; `v:reg3_fn`; `lam:complex`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_MUL] THEN
    SUBST1_TAC(GEN_REWRITE_RULE I [REAL_CNJ]
     (ASSUME `real((pr:reg3_fn->reg3_fn->complex) v v)`)) THEN
    CONV_TAC COMPLEX_RING;
    CBDREG3_USE_TAC "ad" [cbdreg3_sa; cbdreg3_av] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    CBDREG3_USE_TAC "sq" [cbdreg3_av] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    CBDREG3_USE_TAC "l1"
     [cbdreg3_sa; cbdreg3_av; cbdreg3_av; `Cx(qn - &1)`; `Cx qn`] THEN
    DISCH_THEN ACCEPT_TAC;
    USE_THEN "eig" (SUBST1_TAC o SYM) THEN
    CBDREG3_USE_TAC "l1s" [`v:reg3_fn`; cbdreg3_av; `lam:complex`] THEN
    DISCH_THEN SUBST1_TAC THEN
    CBDREG3_USE_TAC "he" [cbdreg3_av; `v:reg3_fn`] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    CBDREG3_USE_TAC "he" [cbdreg3_av; `v:reg3_fn`] THEN
    DISCH_THEN(fun hv ->
      SUBST1_TAC(SYM hv) THEN
      CBDREG3_USE_TAC "ad" [`v:reg3_fn`; cbdreg3_av] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      USE_THEN "oo" SUBST1_TAC THEN
      CBDREG3_USE_TAC "he" [cbdreg3_cv; cbdreg3_av] THEN
      DISCH_THEN SUBST1_TAC THEN
      CBDREG3_USE_TAC "l1s" [`v:reg3_fn`; cbdreg3_av; `c0:complex`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_MUL] THEN
      SUBST1_TAC hv THEN REWRITE_TAC[CNJ_CNJ]);
    USE_THEN "y1" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "y1" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "y2" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "y2" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The third clause on the class space, with the lower bound                 *)
(* norm(xc(uniformizer_idele k u)) <= norm lam pow 2 (stronger than the      *)
(* bound of REG_IWAHORI_EIGENVALUES).                                        *)

let CBDREG3_EIGEN_CLASS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool) lam
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        ~(v = (\gx. Cx(&0))) /\
        cbd_iwahori_u k u v = (\gx. lam * v gx)
        ==> norm(xc(uniformizer_idele k u)) <= norm lam pow 2 /\
            norm lam pow 2 <=
            &(ideal_norm (ring_of_integers k) u) pow 2 *
            norm(xc(uniformizer_idele k u)) /\
            (norm lam pow 2 =
             &(ideal_norm (ring_of_integers k) u) *
             norm(xc(uniformizer_idele k u)) \/
             real(lam pow 2 / xc(uniformizer_idele k u)) /\
             &0 <= Re(lam pow 2 / xc(uniformizer_idele k u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [el 0 cbdreg3_cs_vars; el 1 cbdreg3_cs_vars; el 2 cbdreg3_cs_vars;
    el 4 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 6 cbdreg3_cs_vars]
   GPS_CLASS_SUBSPACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "sa") (LABEL_TAC "ss"))) THEN
  SUBGOAL_THEN
   `!a:reg3_ad^2^2->complex.
        a IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> a IN cbd_cont_members k s0 xc`
  (LABEL_TAC "mem") THENL
   [GEN_TAC THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
     :(reg3_ad^2^2->complex)->bool`;
    `\(a:reg3_ad^2^2->complex) (b:reg3_ad^2^2->complex).
        (measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
         (\x. a x * cnj(b x) *
              Cx(idele_norm k
                  (ring_matrix_det (adele_ring k) x) rpow --md)))`;
    `cbd_iwahori_s (k:A ring) u`; `cbd_iwahori_om (k:A ring) u`;
    `&(ideal_norm (ring_of_integers (k:A ring)) u)`;
    `(xc:reg3_ad->complex) (uniformizer_idele (k:A ring) u)`;
    `lam:complex`; `v:reg3_ad^2^2->complex`] CBDREG3_EIGEN_ABSTRACT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:reg3_ad^2^2->bool`;
    `xc:reg3_ad->complex`; `md:real`] CBDREG3_PAIR_IPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
   let cl = CONJUNCTS th in
   let va = `a:reg3_ad^2^2->complex` and vb = `b:reg3_ad^2^2->complex`
   and vc = `c:reg3_ad^2^2->complex` in
   let adj = [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`;
              el 1 cbdreg3_cs_vars; el 2 cbdreg3_cs_vars; `md:real`;
              el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
              el 6 cbdreg3_cs_vars; `u:A->bool`]
   and mbr = [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`;
              el 1 cbdreg3_cs_vars; el 2 cbdreg3_cs_vars;
              el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
              el 6 cbdreg3_cs_vars; `u:A->bool`] in
   REPEAT CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN USE_THEN "sa" MATCH_MP_TAC THEN CONJ_TAC THEN
     USE_THEN "ss" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     REPEAT STRIP_TAC THEN
     MAP_EVERY (fun t -> CBDREG3_USE_TAC "mem" [t] THEN DISCH_TAC)
      [va; vb; vc] THEN
     MP_TAC(ISPECL [`z1:complex`; va] (el 2 cl)) THEN
     MP_TAC(ISPECL [`z2:complex`; vb] (el 2 cl)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
     MP_TAC(ISPECL
      [`\x:reg3_ad^2^2. z1 * (a:reg3_ad^2^2->complex) x`;
       `\x:reg3_ad^2^2. z2 * (b:reg3_ad^2^2->complex) x`; vc]
      (el 4 cl)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
     MP_TAC(ISPECL [`z1:complex`; va; vc] (el 5 cl)) THEN
     MP_TAC(ISPECL [`z2:complex`; vb; vc] (el 5 cl)) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
     DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC;
     REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 3 cl) THEN CONJ_TAC THEN
     USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(el 6 cl) THEN
     USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
      [MP_TAC(ISPECL (mbr @ [va]) CBDREG3_S_MEMBER);
       MP_TAC(ISPECL (mbr @ [va]) CBDREG3_OM_MEMBER)] THEN
     ASM_REWRITE_TAC[];
     GEN_TAC THEN DISCH_TAC THEN
     MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; va])
       CBDREG3_MEMBER_FACTS) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
      [MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; va] CBDREG3_S_SQUARE) THEN
       ASM_REWRITE_TAC[];
       MP_TAC(ISPECL (cbdreg3_cs_vars @ [`u:A->bool`; va])
         CBDREG3_OM_SQUARE) THEN
       ASM_REWRITE_TAC[]];
     REPEAT STRIP_TAC THENL
      [MP_TAC(ISPECL (adj @ [va; vb]) CBDREG3_S_ADJOINT);
       MP_TAC(ISPECL (adj @ [va; vb]) CBDREG3_OM_ADJOINT)] THEN
     ASM_REWRITE_TAC[];
     REWRITE_TAC[REAL_OF_NUM_LE] THEN
     MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_RESIDUE_CARD) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
     REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
     ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY];
     REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN
     MP_TAC(ISPECL (adj @ [`v:reg3_ad^2^2->complex`]) CBDREG3_OM_FACTOR) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC IDELE_NORM_POS THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
     MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
     DISCH_THEN(MP_TAC o SPEC cbdreg3_om o CONJUNCT1) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
     FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[cbd_iwahori_u])]));;

(* The value of the character at uniformizer_idele k u is not zero when the  *)
(* class space has a nonzero member (CBDREG3_OM_FACTOR: its norm is a power  *)
(* of a positive idele norm).                                                *)

let CBDREG3_CHARACTER_VALUE_POS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb (u:A->bool)
    (v:reg3_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        ~(v = (\gx. Cx(&0)))
        ==> &0 < norm(xc(uniformizer_idele k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
   CBDREG3_LEVEL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDREG3_OM_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC IDELE_NORM_POS THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_OM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG3_EMBED_CLAUSES) THEN
  DISCH_THEN(MP_TAC o SPEC cbdreg3_om o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

(* ========================================================================= *)
(* REG_IWAHORI_OPERATORS: the relations of the constants cbd_iwahori_s and   *)
(* cbd_iwahori_om on a class space of a level, at every prime u of its bad   *)
(* set where the level is Iwahori.                                           *)
(* ========================================================================= *)

let REG_IWAHORI_OPERATORS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev
     ==> (!u. u IN s /\ cbd_iwahori_at k u lev
              ==> (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                       ==> cbd_iwahori_s k u v IN cbd_class_space k s0 xc lev
                         s (cbd_ktypes k) tb /\
                        cbd_iwahori_om k u v IN cbd_class_space k s0 xc lev s
                          (cbd_ktypes k) tb) /\
                  (!v1 v2 c1 c2.
                      v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                      ==> cbd_iwahori_s k u (\gx. c1 * v1 gx + c2 * v2 gx) =
                        (\gx. c1 * cbd_iwahori_s k u v1 gx +
                        c2 * cbd_iwahori_s k u v2 gx) /\
                        cbd_iwahori_om k u (\gx. c1 * v1 gx + c2 * v2 gx) =
                        (\gx. c1 * cbd_iwahori_om k u v1 gx +
                        c2 * cbd_iwahori_om k u v2 gx)) /\
                  (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                       ==> cbd_iwahori_s k u (cbd_iwahori_s k u v) =
                        (\gx. Cx(&(ideal_norm (ring_of_integers k) u) - &1) *
                          cbd_iwahori_s k u v gx +
                        Cx(&(ideal_norm (ring_of_integers k) u)) * v gx) /\
                        cbd_iwahori_om k u (cbd_iwahori_om k u v) =
                        (\gx. xc(uniformizer_idele k u) * v gx)) /\
                  (!s' c f fa fb fs.
                      FINITE s' /\ u IN s' /\
                      cbd_pure_test_fn k (cbd_ktypes k) lev s' f /\
                      is_unit_factorization k s' f fa fb fs /\
                      fs u = (\x. c * cbd_regular_iwahori k u 0 x)
                      ==> !v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes
                        k) tb
                        ==> conv_op k f (cbd_iwahori_s k u v) =
                        cbd_iwahori_s k u (conv_op k f v) /\
                        conv_op k f (cbd_iwahori_om k u v) =
                        cbd_iwahori_om k u (conv_op k f v)) /\
                  (!v1 v2.
                      v1 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                        v2 IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                      ==> (measure_integral (restrict_measure (@m.
                        haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                        (adele_topology k)) m) (s0)) (\x. (cbd_iwahori_s k u
                        v1) x * cnj((v2) x) * Cx(idele_norm k (ring_matrix_det
                        (adele_ring k) x) rpow --(md)))) =
                        (measure_integral (restrict_measure (@m. haar_measure
                          (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                          (adele_topology k)) m) (s0)) (\x. (v1) x *
                          cnj((cbd_iwahori_s k u v2) x) * Cx(idele_norm k
                          (ring_matrix_det (adele_ring k) x) rpow --(md)))) /\
                        (measure_integral (restrict_measure (@m. haar_measure
                          (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                          (adele_topology k)) m) (s0)) (\x. (cbd_iwahori_om k
                          u v1) x * cnj((cbd_iwahori_om k u v2) x) *
                          Cx(idele_norm k (ring_matrix_det (adele_ring k) x)
                          rpow --(md)))) =
                        Cx(norm(xc(uniformizer_idele k u))) *
                          (measure_integral (restrict_measure (@m.
                          haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                          (adele_topology k)) m) (s0)) (\x. (v1) x * cnj((v2)
                          x) * Cx(idele_norm k (ring_matrix_det (adele_ring k)
                          x) rpow --(md)))))) /\
         (!u u' v. u IN s /\ u' IN s /\ ~(u = u') /\
                   cbd_iwahori_at k u lev /\ cbd_iwahori_at k u' lev /\
                   v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                   ==> cbd_iwahori_s k u (cbd_iwahori_s k u' v) =
                       cbd_iwahori_s k u' (cbd_iwahori_s k u v) /\
                       cbd_iwahori_s k u (cbd_iwahori_om k u' v) =
                       cbd_iwahori_om k u' (cbd_iwahori_s k u v) /\
                       cbd_iwahori_om k u (cbd_iwahori_om k u' v) =
                       cbd_iwahori_om k u' (cbd_iwahori_om k u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:reg3_ad^2^2->bool`; `u:A->bool`]
     CBDREG3_LEVEL_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL CBDREG3_S_MEMBER); MP_TAC(SPEC_ALL CBDREG3_OM_MEMBER)]
      THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      CBDREG3_RINV_TAC `u:A->bool` `v1:reg3_ad^2^2->complex` THEN
      CBDREG3_RINV_TAC `u:A->bool` `v2:reg3_ad^2^2->complex` THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC_ALL CBDREG3_S_LINEAR); MP_TAC(SPEC_ALL CBDREG3_OM_LINEAR)]
      THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
       CBDREG3_MEMBER_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL CBDREG3_S_SQUARE) THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         (cbdreg3_cs_vars @ [`u:A->bool`; `v:reg3_ad^2^2->complex`])
         CBDREG3_OM_SQUARE) THEN
        ASM_REWRITE_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL CBDREG3_CONV_CLASS) THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL CBDREG3_S_ADJOINT);
        MP_TAC(SPEC_ALL CBDREG3_OM_ADJOINT)] THEN
      ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL CBDREG3_COMMUTE_CLASS) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* REG_IWAHORI_EIGENVALUES: cbd_iwahori_u k u = cbd_iwahori_s k u o          *)
(* cbd_iwahori_om k u maps the class space to itself; the test function with *)
(* the regular function of exponent n at u acts as its n-th power after the  *)
(* one with the indicator; the location of its eigenvalues.                  *)
(* ========================================================================= *)

let REG_IWAHORI_EIGENVALUES = prove
 (`!(k:A ring) alpha beta s0 xc md lev s u tb.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev /\ u IN s /\ cbd_iwahori_at k u lev
     ==>
           (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                ==> cbd_iwahori_u k u v IN cbd_class_space k s0 xc lev s
                  (cbd_ktypes k) tb) /\
           (!n s' c f fa fb fs f' fb'.
               FINITE s' /\ u IN s' /\
               cbd_pure_test_fn k (cbd_ktypes k) lev s' f /\
               is_unit_factorization k s' f fa fb fs /\
               fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
               cbd_pure_test_fn k (cbd_ktypes k) lev s' f' /\
               is_unit_factorization k s' f' fa fb'
                 (\q. if q = u then (\x. c * cbd_regular_iwahori k u n x)
                      else fs q)
               ==> !v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                       ==> conv_op k f' v = ITER n (cbd_iwahori_u k u)
                         (conv_op k f v)) /\
           (!lam v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                    ~(v = (\gx. Cx(&0))) /\ cbd_iwahori_u k u v = (\gx. lam *
                      v gx)
                    ==> &1 / &4 * norm(xc(uniformizer_idele k u)) <
                        norm lam pow 2 /\
                        norm lam pow 2 <=
                        &(ideal_norm (ring_of_integers k) u) pow 2 *
                        norm(xc(uniformizer_idele k u)) /\
                        (norm lam pow 2 =
                        &(ideal_norm (ring_of_integers k) u) *
                        norm(xc(uniformizer_idele k u)) \/
                        real(lam pow 2 / xc(uniformizer_idele k u)) /\
                        &0 <= Re(lam pow 2 / xc(uniformizer_idele k u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cbd_iwahori_u] THEN
    MP_TAC(ISPECL
     [el 0 cbdreg3_cs_vars; `alpha:real`; `beta:real`; el 1 cbdreg3_cs_vars;
      el 2 cbdreg3_cs_vars; el 3 cbdreg3_cs_vars; el 4 cbdreg3_cs_vars;
      el 6 cbdreg3_cs_vars; `u:A->bool`;
      `cbd_iwahori_om (k:A ring) u (v:reg3_ad^2^2->complex)`]
     CBDREG3_S_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC_ALL CBDREG3_OM_MEMBER) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL CBDREG3_POWER_CLASS) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL CBDREG3_CHARACTER_VALUE_POS) THEN
    MP_TAC(SPEC_ALL CBDREG3_EIGEN_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC(CONJUNCT1 th)) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The end: the type abbreviations of this file are removed, the interface   *)
(* and the type invention flag are restored.                                 *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "reg3_ad";;
remove_type_abbrev "reg3_fa";;
remove_type_abbrev "reg3_lf";;
remove_type_abbrev "reg3_ix";;
remove_type_abbrev "reg3_rs";;
remove_type_abbrev "reg3_fn";;
remove_type_abbrev "reg3_op";;
the_interface := cbd_reg_eigen_saved_interface;;
type_invention_error := cbd_reg_eigen_saved_tie;;
