(* ========================================================================= *)
(* The fibres of base change and simplicity (Langlands-Tunnell).             *)
(*                                                                           *)
(* For a cyclic extension l of prime degree p of a number field k:           *)
(*                                                                           *)
(*  FIB_ARTIN_CHARACTER: a Hecke character of k of finite order that is 1    *)
(*    at the uniformizers of the primes that split in l and a primitive      *)
(*    p-th root of unity at those of the inert ones (a faithful character of *)
(*    the Galois group through the Artin map; the Frobenius is trivial iff   *)
(*    the residue degrees are 1).                                            *)
(*  FINITE_ORDER_HECKE_CHARACTER_POW: powers of a Hecke character of finite  *)
(*    order.                                                                 *)
(*  FIB_SELF_PRODUCT_UNBOUNDED, FIB_TWISTS_UNBOUNDED: the Euler product of   *)
(*    the Rankin-Selberg factors of a unitary table with itself, and the     *)
(*    product over the twists by the powers of the Artin character against   *)
(*    the table below, are not bounded on any interval (1,1+d) when the      *)
(*    sums of norm(a P)^2 / N(P) diverge. Method: at a good prime the factor *)
(*    is at least exp(norm(a P)^2 N(P)^-x) (EULER_FACTOR_4_UNITARY_LOWER_    *)
(*    BOUND); the finitely many other primes are removed (their factors      *)
(*    have finitely many zeros, so they are bounded below near 1); the       *)
(*    product over the twists at a prime P is the product of the factors of  *)
(*    the table above at the primes over P (P split: p equal factors; P      *)
(*    inert: the product over the p-th roots of unity, CPRODUCT_ONE_SUB_     *)
(*    ROOTS_UNITY); a bound for the products near 1 bounds the finite sums   *)
(*    at x = 1.                                                              *)
(*  FIB_CONJUGATE_BASE_CHANGE: the formal base change of the seed to the     *)
(*    field K6 of the tower is invariant under the Galois group of K over    *)
(*    the rationals (a lift to K6 permutes the primes over a prime and       *)
(*    keeps the residue degrees; G1_SEED_INVARIANT).                         *)
(*  FIB_CLASS_SPACE_KTYPE: a spherical class space with a nonzero member     *)
(*    has the trivial K-type (RS_MEMBER_SPHERICAL).                          *)
(*  FIB_CLASS_SIMPLE_OF_ORTH: a class space that is not simple has two       *)
(*    nonzero members all of whose right translates by finite elements that  *)
(*    are integral outside the bad set are orthogonal. Method: the class     *)
(*    space is an inner product space of finite dimension for the weighted   *)
(*    pairing on the slab domain (GPS_CLASS_SUBSPACE, STF_CLASS_POSITIVE,    *)
(*    GPS_FINDIM); x1 in a proper stable subspace V, x2 orthogonal to V; the *)
(*    pairing of the translates by g1, g2 is a multiple of the pairing of    *)
(*    the translate of x1 by g2^-1 g1 with x2 (the tree's adjoint of a right *)
(*    translation, RS_TRANSLATE), and the test function of the double coset  *)
(*    of that element (STF_LEVEL_DOUBLE_COSET) maps x1 into V.               *)
(*  FIB_FIBRE, FIB_SIMPLE, FIB_SIMPLE_K6, FIB_SIMPLE_K: the crossing         *)
(*    statements, derived from the statements above and the statements of    *)
(*    the other files.                                                       *)
(*                                                                           *)
(* Theorems of other files: G1_TOWER (FLT/cbd_tower_join.ml) and the         *)
(* normal subgroup lt_quat_h (FLT/ltresidual.ml); GPS_CLASS_SUBSPACE,        *)
(* GPS_FINDIM, RS_TRANSLATE, STF_LEVEL_DOUBLE_COSET, STF_CLASS_POSITIVE      *)
(* (FLT/cbd_gps_class.ml, cbd_stf_translate.ml, cbd_stf_doublecoset.ml,      *)
(* cbd_stf_operator.ml); the lemmas on family_products                       *)
(* (Multivariate/family_sums.ml); RS_INEQUALITY, RS_ORTH                     *)
(* (FLT/cbd_rs_inequality.ml); FIB_CONJUGATE_CHARACTER,                      *)
(* FIB_CONJUGATE_TABLE (FLT/cbd_fib_conjugate.ml, cbd_fib_table.ml).         *)
(*                                                                           *)
(* The file uses EULER_FACTOR_4_UNITARY_LOWER_BOUND,                         *)
(* CPRODUCT_ONE_SUB_ROOTS_UNITY (Multivariate/euler_factors.ml);             *)
(* IPS_FINITE_DIMENSIONAL_PROPER_SUBSPACE_ORTHOGONAL (FLT/cbd_rs_orth.ml);   *)
(* RS_MEMBER_SPHERICAL (FLT/cbd_rs_arch.ml); G1_SEED_UNITARY, G1_DIVERGENCE  *)
(* (FLT/cbd_seed.ml); G1_SEED_INVARIANT (FLT/cbd_seed_frob.ml); D12_TWIST,   *)
(* D12_TWIST_BC (FLT/cbd_twist.ml). Numeral priorities are pinned for the    *)
(* text and the interface is restored at the end; type_invention_error is on *)
(* for the text.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 84 theorems of this file are kept.  *)

let cbd_fib_fibre_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* LT_G4_QUAT_H_SUBGROUP, LT_G4_QUAT_H_NORMAL (FLT/ltresidual.ml: files      *)
(* of its needs closure use eta as a variable, and eta is a constant once    *)
(* FLT/cbd_defs.ml is loaded: it is hidden for this load, unless it is       *)
(* hidden already), and G1_TOWER.                                            *)
let cbd_fib_fibre_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/ltresidual.ml";;
if not cbd_fib_fibre_eta_hidden then unhide_constant "eta";;
type_invention_error := false;;
needs "FLT/cbd_tower_join.ml";;
(* GPS_CLASS_SUBSPACE, GPS_FINDIM, RS_TRANSLATE, STF_LEVEL_DOUBLE_COSET,     *)
(* STF_CLASS_POSITIVE.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_translate.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_doublecoset.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* RS_INEQUALITY, RS_ORTH, and the lemmas RSP_W0_IN_KTYPES,                  *)
(* RSO_PAIRING_INTEGRABLE, RSWA_LOCAL_AT_MAP_ALT, RSWA_LOCAL_HOM, whose      *)
(* files are loaded by the first line already.                               *)
type_invention_error := false;;
needs "FLT/cbd_rs_inequality.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_factorization.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker_base.ml";;
(* FIB_CONJUGATE_CHARACTER, FIB_CONJUGATE_TABLE.                             *)
type_invention_error := false;;
needs "FLT/cbd_fib_conjugate.ml";;
type_invention_error := false;;
needs "FLT/cbd_fib_table.ml";;
(* G1_SEED_UNITARY, G1_DIVERGENCE.                                           *)
type_invention_error := false;;
needs "FLT/cbd_seed.ml";;
(* G1_SEED_INVARIANT.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_seed_frob.ml";;
(* EULER_FACTOR_4_UNITARY_LOWER_BOUND, CPRODUCT_ONE_SUB_ROOTS_UNITY.         *)
type_invention_error := false;;
needs "Multivariate/euler_factors.ml";;
(* IPS_FINITE_DIMENSIONAL_PROPER_SUBSPACE_ORTHOGONAL.                        *)
type_invention_error := false;;
needs "FLT/cbd_rs_orth.ml";;
(* D12_TWIST, D12_TWIST_BC.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_twist.ml";;
(* RS_MEMBER_SPHERICAL.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_arch.ml";;
type_invention_error := true;;

let cbd_fib_fibre_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* naming the witnesses of nested existentials without writing their types *)
let rec FIBB_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (FIBB_CHOOSE rest ttac) th;;

(* the free variable of a goal with a given name *)
let fibb_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("fibb_fv: no free variable "^name);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Powers of a Hecke character of finite order.                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORDER_HECKE_CHARACTER_POW = prove
 (`!(k:A ring) om n.
     number_field k /\ finite_order_hecke_character k om
     ==> finite_order_hecke_character k (\z. om z pow n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_POW_MUL; COMPLEX_POW_ONE;
                 CONTINUOUS_MAP_COMPLEX_POW];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    ASM_SIMP_TAC[COMPLEX_POW_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* A finite cyclic group has a faithful complex character.                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_CYCLIC_GROUP_FAITHFUL_CHARACTER = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ cyclic_group G
        ==> ?chi. group_monomorphism (G,unit_group complex_ring) chi`,
  GEN_TAC THEN REWRITE_TAC[CYCLIC_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] CARRIER_SUBGROUP_GENERATED_BY_SING) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = group_element_order G (x:A)` THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `!u:A. u IN group_carrier G ==> ?n. u = group_pow G x n`
    (LABEL_TAC "car") THENL
     [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC]) THEN
  DISCH_TAC THEN
  ABBREV_TAC `chi = \u:A. cexp(Cx(&2) * Cx pi * ii *
                              Cx(&(@n. u = group_pow G x n) / &d))` THEN
  SUBGOAL_THEN
   `!n. (chi:A->complex)(group_pow G x n) =
        cexp(Cx(&2) * Cx pi * ii * Cx(&n / &d))`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "chi" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`;
                   `@m. group_pow G (x:A) n = group_pow G x m`; `n:num`]
           GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `n:num` THEN REFL_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `chi:A->complex` THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING;
              SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?m. u:A = group_pow G x m`
     (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[CEXP_NZ];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?m. u:A = group_pow G x m`
     (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?n. v:A = group_pow G x n`
     (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; real_div; REAL_ADD_RDISTRIB; CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN `?m. u:A = group_pow G x m`
     (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?n. v:A = group_pow G x n`
     (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ; GROUP_POW_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Residue degrees of the primes above one prime in a Galois extension of    *)
(* number fields are equal.                                                  *)
(* ------------------------------------------------------------------------- *)

let FIBB_EXP_INJ = prove
 (`!x m n. 2 <= x /\ x EXP m = x EXP n ==> m = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EQ_EXP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let NUMBER_FIELD_GALOIS_RESIDUE_DEGREE_EQ = prove
 (`!(h:A->B) k l p Q Q'.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        prime_ideal (ring_of_integers l) Q' /\ IMAGE h p SUBSET Q'
        ==> residue_degree (ring_of_integers k,ring_of_integers l) h Q' =
            residue_degree (ring_of_integers k,ring_of_integers l) h Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`; `Q:B->bool`]
    NUMBER_FIELD_IDEAL_NORM_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q':B->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FIBB_EXP_INJ THEN
  EXISTS_TAC `ideal_norm (ring_of_integers k) (p:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* The Artin character of a cyclic extension of prime degree.                *)
(* ========================================================================= *)

(* The local value of a faithful character at an unramified prime: its       *)
(* order divides the order of the group, and it is 1 iff all residue degrees *)
(* above the prime are 1.                                                    *)

let FIBB_ARTIN_LOCAL = prove
 (`!(k:A ring) (l:B ring) h ps P.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     group_monomorphism (galois_group(k,l) h,unit_group complex_ring) ps /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     artin_unramified_at (k,l) h ps P
     ==> artin_local_value (k,l) h ps P pow
         CARD(group_carrier(galois_group(k,l) h)) = Cx(&1) /\
         (artin_local_value (k,l) h ps P = Cx(&1) <=>
          !Q. Q IN prime_fibre (k,l) h P
              ==> residue_degree (ring_of_integers k,ring_of_integers l) h Q =
                  1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT_EQ;
              CONJUNCT1(CONJUNCT2 UNIT_GROUP_COMPLEX_RING);
              CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "inj" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[artin_local_value] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [artin_unramified_at]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\
                       IMAGE (h:A->B) P SUBSET Q` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group (k:A ring,l:B ring) h
                    (ring_of_integers l) Q0) = {I}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(a:B->B) IN s /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `inertia_group (k:A ring,l:B ring) h
                      (ring_of_integers l) Q0` GROUP_ID) THEN
      REWRITE_TAC[INERTIA_GROUP];
      X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
      USE_THEN "inj" (MP_TAC o SPEC `s:B->B`) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC
         `(s:B->B) IN group_carrier(inertia_group (k:A ring,l:B ring) h
                                      (ring_of_integers l) Q0)` THEN
        REWRITE_TAC[inertia_group] THEN
        SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fb = frobenius_element (k:A ring,l:B ring) h
                     (ring_of_integers l) Q0` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `fb:B->B`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ps:(B->B)->complex`) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
    REWRITE_TAC[GROUP_POW_UNIT_GROUP_COMPLEX_RING] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "inj" (MP_TAC o SPEC `fb:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `fb:B->B`]
    GROUP_ELEMENT_ORDER_EQ_1) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q0:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_GALOIS_RESIDUE_DEGREE_EQ) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let FIB_ARTIN_CHARACTER = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> ?om. finite_order_hecke_character k om /\
              (!z. ring_unit (adele_ring l) z
                   ==> om(idelic_norm (k,l) h z) = Cx(&1)) /\
              (real_infinite_places k = {}
               ==> !z. ring_unit (adele_ring k) z /\
                       SND z = ring_1(finite_adele_ring(ring_of_integers k))
                       ==> om z = Cx(&1)) /\
              (?t. FINITE t /\
                   !P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ ~(P IN t)
                       ==> om(uniformizer_idele k P) pow
                           (extension_degree (k,l) h) = Cx(&1) /\
                           (om(uniformizer_idele k P) = Cx(&1) <=>
                            !Q. Q IN prime_fibre (k,l) h P
                                ==> residue_degree
                                     (ring_of_integers k,ring_of_integers l)
                                     h Q = 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group (k:A ring,l:B ring) h)) =
    extension_degree (k,l) h`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CYCLIC_GROUP_ALT] THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `galois_group (k:A ring,l:B ring) h`
    FINITE_CYCLIC_GROUP_FAITHFUL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ps:(B->B)->complex`) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ps:(B->B)->complex`]
    HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_STRONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `om:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
   (fun th ->
      match CONJUNCTS th with
        [a1;a2;a3;a4;a5;a6;a7] ->
          ASSUME_TAC a1 THEN LABEL_TAC "fin" a2 THEN LABEL_TAC "loc" a3 THEN
          LABEL_TAC "nrm" a6 THEN LABEL_TAC "inf" a7
      | _ -> failwith "FIB_ARTIN_CHARACTER: conjuncts")) THEN
  EXISTS_TAC
   `om:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "nrm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY] THEN DISCH_TAC THEN
    GEN_TAC THEN STRIP_TAC THEN USE_THEN "inf" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~artin_unramified_at (k:A ring,l:B ring) h ps P}` THEN
    CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ps:(B->B)->complex`;
                   `P:A->bool`] FIBB_ARTIN_LOCAL) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The conjugates of a table with base change the seed.                      *)
(* ========================================================================= *)

(* An automorphism of K over the prime field lifts to K6: both fields are    *)
(* normal over the prime field (lt_det_ker and lt_quat_h are normal          *)
(* subgroups; the second by LT_G4_QUAT_H_NORMAL of FLT/ltresidual.ml).       *)

let FIBB_TOWER_LIFT = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) s.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     s IN group_carrier(galois_group
            (subfield_generated L {},
             subfield_generated L (fixed_field L (lt_det_ker L e))) I)
     ==> fixed_field L (lt_det_ker L e) subfield_of L /\
         fixed_field L (lt_quat_h L e) subfield_of L /\
         fixed_field L (lt_det_ker L e) SUBSET fixed_field L (lt_quat_h L e) /\
         ?s'. s' IN group_carrier(galois_group
                 (subfield_generated L {},
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I) /\
              !x. x IN fixed_field L (lt_det_ker L e) ==> s' x = s x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (INST_TYPE [`:A`,`:B`] LT_G4_QUAT_H_SUBGROUP)) THEN
  SUBGOAL_THEN
   `lt_quat_h L (e:(A->A)->int^2^2) normal_subgroup_of
    galois_group(subfield_generated L {},L) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (INST_TYPE [`:A`,`:B`] LT_G4_QUAT_H_NORMAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)) SUBSET
    fixed_field L (lt_quat_h L e)`
  (LABEL_TAC "sub") THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_QUAT_H_ID th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `lt_det_ker L (e:(A->A)->int^2^2)`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `lt_quat_h L (e:(A->A)->int^2^2)`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `fixed_field L (lt_det_ker L (e:(A->A)->int^2^2))`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION o
    CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION o
    CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `fixed_field L (lt_det_ker L (e:(A->A)->int^2^2))`]
    GALOIS_GROUP_RESTRICTION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`; `L:A ring`;
                 `fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(LABEL_TAC "r6" o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o check (fun a ->
      is_comb(concl a) && rator(concl a) = `(IN) (s:A->A)`)) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\x:A. if x IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))
          then (f:A->A) x else x` THEN
  CONJ_TAC THENL
   [USE_THEN "r6" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "sub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* An automorphism s' of l that extends an automorphism s of k (both over    *)
(* k0, all on one type): the image of a prime of l is a prime, its           *)
(* contraction is the image of the contraction, with the same residue        *)
(* degree over k.                                                            *)

let FIBB_CONJUGATE_PRIME = prove
 (`!(k0:A ring) k l s s' Q.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) I /\
     s IN group_carrier(galois_group(k0,k) I) /\
     s' IN group_carrier(galois_group(k0,l) I) /\
     (!x. x IN ring_carrier k ==> s' x = s x) /\
     prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
     ==> prime_ideal (ring_of_integers l) (IMAGE s' Q) /\
         ~(IMAGE s' Q = {ring_0 l}) /\
         {x | x IN ring_carrier(ring_of_integers k) /\ x IN IMAGE s' Q} =
         IMAGE s {x | x IN ring_carrier(ring_of_integers k) /\ x IN Q} /\
         residue_degree (ring_of_integers k,ring_of_integers l) I
                        (IMAGE s' Q) =
         residue_degree (ring_of_integers k,ring_of_integers l) I Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ext" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (IMAGE (s':A->A) Q) /\
    ~(IMAGE s' Q = {ring_0 (l:A ring)})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `l:A ring`; `s':A->A`; `Q:A->bool`]
      GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(x:A) (y:A). (s':A->A) x = s' y <=> x = y`
   (LABEL_TAC "inj") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      free_in `s':A->A` (concl th))) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP PERMUTES_INJECTIVE);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (s:A->A) (ring_carrier(ring_of_integers k)) =
    ring_carrier(ring_of_integers k)`
  (LABEL_TAC "sok") THENL
   [MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `k:A ring`; `s:A->A`]
      GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(ring_of_integers k) /\ x IN IMAGE (s':A->A) Q} =
    IMAGE s {x | x IN ring_carrier(ring_of_integers k) /\ x IN Q}`
  (LABEL_TAC "con") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:A`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
      SUBGOAL_THEN
       `(s':A->A) y IN IMAGE (s:A->A) (ring_carrier(ring_of_integers k))`
      MP_TAC THENL
       [USE_THEN "sok" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `z:A = y` SUBST_ALL_TAC THENL
       [REMOVE_THEN "inj" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:A`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "sok" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "ext" MATCH_MP_TAC THEN
        ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = {x:A | x IN ring_carrier(ring_of_integers k) /\ x IN Q}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `p:A->bool`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `k:A ring`; `s:A->A`; `P:A->bool`]
    GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (I:A->A) (IMAGE (s:A->A) P) SUBSET IMAGE (s':A->A) Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I] THEN USE_THEN "con" (SUBST1_TAC o SYM) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `IMAGE (s:A->A) P`;
                 `IMAGE (s':A->A) Q`] RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `l:A ring`; `s':A->A`; `Q:A->bool`]
    NUMBER_FIELD_IDEAL_NORM_CONJUGATE) THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `k:A ring`; `s:A->A`; `P:A->bool`]
    NUMBER_FIELD_IDEAL_NORM_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIBB_EXP_INJ THEN
  EXISTS_TAC `ideal_norm (ring_of_integers k) (P:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let FIB_CONJUGATE_BASE_CHANGE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> (!s N (a:(A->bool)->complex) (b:(A->bool)->complex).
            s IN group_carrier(galois_group
                   ((subfield_generated L {}):A ring,
                    (subfield_generated L
                       (fixed_field L (lt_det_ker L e))):A ring) I) /\
            agrees_away_from_finite
              ((subfield_generated L (fixed_field L (lt_quat_h L e))):A ring)
              (formal_base_change
                 ((subfield_generated L (fixed_field L (lt_det_ker L e))),
                  (subfield_generated L (fixed_field L (lt_quat_h L e))))
                 I complex_ring (N,a,b))
              (eigensystem_map lt_iota
                 (lt_lift_trace_seed L e (lt_quat_h L e)))
            ==> agrees_away_from_finite
                  (subfield_generated L (fixed_field L (lt_quat_h L e)))
                  (formal_base_change
                     ((subfield_generated L (fixed_field L (lt_det_ker L e))),
                      (subfield_generated L (fixed_field L (lt_quat_h L e))))
                     I complex_ring
                     (N,(\P. a(IMAGE s P)),(\P. b(IMAGE s P))))
                  (eigensystem_map lt_iota
                     (lt_lift_trace_seed L e (lt_quat_h L e))))`,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN
  MAP_EVERY X_GEN_TAC
   [`s:A->A`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] THEN
  USE_THEN "hyp" STRIP_ASSUME_TAC THEN
  USE_THEN "hyp" (fun h ->
    let cs = CONJUNCTS(MATCH_MP G1_TOWER h) in
    ASSUME_TAC(el 1 cs) THEN ASSUME_TAC(el 2 cs) THEN
    FIBB_CHOOSE ["sg3"; "hq"; "sgq"]
     (ASSUME_TAC o el 2 o CONJUNCTS o REWRITE_RULE[cbd_cyclic_extension] o
      CONJUNCT1) (el 7 cs)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `?NL AL BL.
      eigensystem_map lt_iota
        (lt_lift_trace_seed (L:A ring) e (lt_quat_h L e)) =
      (NL:A->bool,AL:(A->bool)->complex,BL:(A->bool)->complex)`
  (FIBB_CHOOSE ["NL"; "AL"; "BL"] (LABEL_TAC "seed")) THENL
   [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  USE_THEN "seed" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `s:A->A`]
    FIBB_TOWER_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s':A->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ext")))))) THEN
  USE_THEN "hyp" (fun h ->
    MP_TAC(SPECL [`s':A->A`; `NL:A->bool`; `AL:(A->bool)->complex`;
                  `BL:(A->bool)->complex`]
            (MATCH_MP G1_SEED_INVARIANT h))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  EXISTS_TAC `t2 UNION {Q:A->bool | IMAGE (s':A->A) Q IN t1}` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC FINITE_IMAGE_INJ THEN
    ASM_REWRITE_TAC[INJECTIVE_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      free_in `s':A->A` (concl th))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated L {}:A ring`;
    `subfield_generated L (fixed_field L (lt_det_ker L e)):A ring`;
    `subfield_generated L (fixed_field L (lt_quat_h L e)):A ring`;
    `s:A->A`; `s':A->A`; `Q:A->bool`] FIBB_CONJUGATE_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  STRIP_TAC THEN
  USE_THEN "bc" (MP_TAC o SPEC `IMAGE (s':A->A) Q`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `Q:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Euler products of Rankin-Selberg factors near 1.                          *)
(* ========================================================================= *)

(* The zeros of one factor in the real variable are finite: the factor is    *)
(* the inverse of a polynomial with constant term 1 at Cx(&n rpow (--x)).    *)

let FIBB_QUARTIC_ROOTS_FINITE = prove
 (`!c1 c2 c3 c4.
     FINITE {z | Cx(&1) - c1 * z + c2 * z pow 2 - c3 * z pow 3 +
                 c4 * z pow 4 = Cx(&0)}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`4`;
    `\i. if i = 0 then Cx(&1) else if i = 1 then --c1
         else if i = 2 then c2 else if i = 3 then --c3 else (c4:complex)`]
   COMPLEX_POLYFUN_FINITE_ROOTS) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `0` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

let FIBB_RS_FACTOR_ZEROS_FINITE = prove
 (`!a1 b1 a2 b2 n.
     2 <= n
     ==> FINITE {x | cbd_rs_factor a1 b1 a2 b2 (Cx(&n rpow (--x))) =
                     Cx(&0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_rs_factor; COMPLEX_INV_EQ_0] THEN
  MP_TAC(ISPECL
   [`\x:real. Cx(&n rpow (--x))`;
    `{z | Cx(&1) - (a1 * cnj a2) * z +
          (a1 pow 2 * cnj b2 + cnj a2 pow 2 * b1 - Cx(&2) * b1 * cnj b2) *
          z pow 2 -
          (a1 * cnj a2 * b1 * cnj b2) * z pow 3 +
          (b1 pow 2 * cnj b2 pow 2) * z pow 4 = Cx(&0)}`]
   FINITE_IMAGE_INJ) THEN
  REWRITE_TAC[FIBB_QUARTIC_ROOTS_FINITE; IN_ELIM_THM; CX_INJ] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `&0 < &n /\ ~(&n = &1)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_INJ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

(* A finite set of reals stays away from 1 on the right.                     *)

let FIBB_FINITE_REAL_GAP = prove
 (`!s:real->bool.
     FINITE s ==> ?d. &0 < d /\ !x. x IN s /\ &1 < x ==> &1 + d <= x`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    MAP_EVERY X_GEN_TAC [`a:real`; `s:real->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
    ASM_CASES_TAC `&1 < a` THENL
     [EXISTS_TAC `min d (a - &1)` THEN REWRITE_TAC[IN_INSERT] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THENL
       [ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC];
      EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]]]]);;

(* A lower bound for finitely many factors on an interval to the right of 1. *)

let FIBB_NORM_MUL_CX_POW_LE = prove
 (`!c r k. &0 <= r /\ r <= &1 ==> norm(c * Cx r pow k) <= norm c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC);;

let FIBB_RS_FACTOR_LOWER_NEAR_ONE = prove
 (`!a1 b1 a2 b2 n.
     2 <= n
     ==> ?d c. &0 < d /\ &0 < c /\
               !x. &1 < x /\ x < &1 + d
                   ==> c <= norm(cbd_rs_factor a1 b1 a2 b2
                                   (Cx(&n rpow (--x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `{x | cbd_rs_factor a1 b1 a2 b2 (Cx(&n rpow (--x))) = Cx(&0)}`
   FIBB_FINITE_REAL_GAP) THEN
  ASM_SIMP_TAC[FIBB_RS_FACTOR_ZEROS_FINITE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gap"))) THEN
  EXISTS_TAC `d:real` THEN
  EXISTS_TAC
   `inv(&1 + norm(a1 * cnj a2) +
        norm(a1 pow 2 * cnj b2 + cnj a2 pow 2 * b1 - Cx(&2) * b1 * cnj b2) +
        norm(a1 * cnj a2 * b1 * cnj b2) +
        norm(b1 pow 2 * cnj b2 pow 2))` THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= e
      ==> &0 < &1 + a + b + c + e`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(cbd_rs_factor a1 b1 a2 b2 (Cx(&n rpow (--x))) = Cx(&0))`
  MP_TAC THENL
   [DISCH_TAC THEN USE_THEN "gap" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `x < &1 + d` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n rpow (--x) /\ &n rpow (--x) <= &1` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
      MP_TAC(ISPECL [`--x:real`; `&0:real`; `&n:real`] RPOW_MONO_LE) THEN
      REWRITE_TAC[RPOW_POW; real_pow] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN UNDISCH_TAC `2 <= n` THEN
        ARITH_TAC;
        UNDISCH_TAC `&1 < x` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SPEC_TAC(`&n rpow (--x)`,`r:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_rs_factor; COMPLEX_INV_EQ_0; COMPLEX_NORM_INV] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
  SUBGOAL_THEN
   `Cx(&1) - a1 * cnj a2 * Cx r +
    (a1 pow 2 * cnj b2 + cnj a2 pow 2 * b1 - Cx(&2) * b1 * cnj b2) *
    Cx r pow 2 -
    a1 * cnj a2 * b1 * cnj b2 * Cx r pow 3 +
    b1 pow 2 * cnj b2 pow 2 * Cx r pow 4 =
    Cx(&1) - (a1 * cnj a2) * Cx r pow 1 +
    (a1 pow 2 * cnj b2 + cnj a2 pow 2 * b1 - Cx(&2) * b1 * cnj b2) *
    Cx r pow 2 -
    (a1 * cnj a2 * b1 * cnj b2) * Cx r pow 3 +
    (b1 pow 2 * cnj b2 pow 2) * Cx r pow 4`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= &1 /\ norm b <= nb /\ norm c <= nc /\
    norm d <= nd /\ norm e <= ne
    ==> norm(a - b + c - d + e) <= &1 + nb + nc + nd + ne`) THEN
  ASM_SIMP_TAC[FIBB_NORM_MUL_CX_POW_LE] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL]);;

let FIBB_RS_FACTORS_LOWER_NEAR_ONE = prove
 (`!(A1:W->complex) B1 A2 B2 (nn:W->num) t.
     FINITE t /\ (!p. p IN t ==> 2 <= nn p)
     ==> ?d c. &0 < d /\ &0 < c /\
               !x. &1 < x /\ x < &1 + d
                   ==> c <= norm(cproduct t
                         (\p. cbd_rs_factor (A1 p) (B1 p) (A2 p) (B2 p)
                                (Cx(&(nn p) rpow (--x)))))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`t:W->bool`,`t:W->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_LT_01; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:W`; `t:W->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` (X_CHOOSE_THEN `c0:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`(A1:W->complex) q`; `(B1:W->complex) q`; `(A2:W->complex) q`;
    `(B2:W->complex) q`; `(nn:W->num) q`]
   FIBB_RS_FACTOR_LOWER_NEAR_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `c1:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`min d0 d1`; `c1 * c0`] THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_MUL; CPRODUCT_CLAUSES] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x < &1 + min d0 d1` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x < &1 + min d0 d1` THEN REAL_ARITH_TAC]);;

(* Enlarging the finite set of excluded indices of a bounded product, on a   *)
(* smaller interval.                                                         *)

let FIBB_PRODUCTS_REMOVE = prove
 (`!(sp:W->bool) (A1:W->complex) B1 A2 B2 (nn:W->num) s' t bd d.
     (!p. p IN sp ==> 2 <= nn p) /\
     FINITE s' /\ FINITE t /\ s' SUBSET t /\ &0 < d /\
     (!x. &1 < x /\ x < &1 + d
          ==> ?z. ((\p. cbd_rs_factor (A1 p) (B1 p) (A2 p) (B2 p)
                          (Cx(&(nn p) rpow (--x)))) family_products z)
                  {p | p IN sp /\ ~(p IN s')} /\
                  norm z <= bd)
     ==> ?bd' d'.
           &0 < d' /\ d' <= d /\
           !x. &1 < x /\ x < &1 + d'
               ==> ?z. ((\p. cbd_rs_factor (A1 p) (B1 p) (A2 p) (B2 p)
                               (Cx(&(nn p) rpow (--x)))) family_products z)
                       {p | p IN sp /\ ~(p IN t)} /\
                       norm z <= bd'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bdd")))))) THEN
  ABBREV_TAC `ex = {p:W | p IN sp /\ p IN t /\ ~(p IN s')}` THEN
  SUBGOAL_THEN
   `FINITE(ex:W->bool) /\ (!p. p IN ex ==> 2 <= (nn:W->num) p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:W->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "nn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`A1:W->complex`; `B1:W->complex`; `A2:W->complex`; `B2:W->complex`;
    `nn:W->num`; `ex:W->bool`] FIBB_RS_FACTORS_LOWER_NEAR_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "low"))))) THEN
  MAP_EVERY EXISTS_TAC [`bd / c1`; `min d d1`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "bdd" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x < &1 + min d d1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "low" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x < &1 + min d d1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \p:W. cbd_rs_factor (A1 p) (B1 p) (A2 p) (B2 p)
                 (Cx(&(nn p) rpow (--x)))` THEN
  DISCH_TAC THEN
  EXISTS_TAC `z / cproduct ex (f:W->complex)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`{p:W | p IN sp /\ ~(p IN s')}`; `ex:W->bool`; `f:W->complex`;
      `z:complex`] FAMILY_PRODUCTS_DIFF_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "ex" THEN SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `p:W` THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `cproduct ex (f:W->complex) = Cx(&0)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p:W` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `c1 <= norm(cproduct ex (f:W->complex))` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN UNDISCH_TAC `&0 < c1` THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(s':W->bool) SUBSET t` THEN EXPAND_TAC "ex" THEN
      SET_TAC[]];
    REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    TRANS_TAC REAL_LE_TRANS `norm(z:complex) / c1` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]]);;

(* The factor in terms of the parameters; the factor of a pair of unitary    *)
(* parameters with itself is real and at least exp(norm(al + be) pow 2 * x). *)

let FIBB_RS_FACTOR_PARAMS = prove
 (`!x1 y1 x2 y2 w.
     cbd_rs_factor (x1 + y1) (x1 * y1) (x2 + y2) (x2 * y2) w =
     inv((Cx(&1) - x1 * cnj x2 * w) * (Cx(&1) - x1 * cnj y2 * w) *
         (Cx(&1) - y1 * cnj x2 * w) * (Cx(&1) - y1 * cnj y2 * w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_rs_factor; CNJ_ADD; CNJ_MUL] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let FIBB_RS_FACTOR_SELF_LOWER = prove
 (`!al be x.
     norm al = &1 /\ norm be = &1 /\ &0 <= x /\ x < &1
     ==> real(cbd_rs_factor (al + be) (al * be) (al + be) (al * be) (Cx x)) /\
         exp(norm(al + be) pow 2 * x) <=
         Re(cbd_rs_factor (al + be) (al * be) (al + be) (al * be) (Cx x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FIBB_RS_FACTOR_PARAMS] THEN
  MATCH_MP_TAC EULER_FACTOR_4_UNITARY_LOWER_BOUND THEN ASM_REWRITE_TAC[]);;

(* Partial sums of the exponents of a bounded product of real factors.       *)

let FIBB_PRODUCTS_PARTIAL_SUM = prove
 (`!(sp:W->bool) (wf:W->real) (fc:W->complex) bd z t.
     (!p. p IN sp ==> real(fc p) /\ exp(wf p) <= Re(fc p) /\ &0 <= wf p) /\
     (fc family_products z) sp /\ norm z <= bd /\
     FINITE t /\ t SUBSET sp
     ==> sum t wf <= bd - &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`sp:W->bool`; `\p:W. Re(fc p)`; `z:complex`; `t:W->bool`]
    FAMILY_PRODUCTS_POS_PARTIAL_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:W` THEN DISCH_TAC THEN
      USE_THEN "fc" (MP_TAC o SPEC `p:W`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(SPEC `(wf:W->real) p` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(INST_TYPE [`:W`,`:A`] FAMILY_PRODUCTS_EQ) THEN
      EXISTS_TAC `fc:W->complex` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:W` THEN DISCH_TAC THEN
      USE_THEN "fc" (MP_TAC o SPEC `p:W`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[REAL] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `product t (\x:W. exp(wf x)) <= product t (\p. Re((fc:W->complex) p))`
  MP_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    X_GEN_TAC `p:W` THEN DISCH_TAC THEN
    USE_THEN "fc" (MP_TAC o SPEC `p:W`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(t:W->bool) SUBSET sp` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `sum t (wf:W->real)` REAL_EXP_LE_X) THEN
  ASM_SIMP_TAC[REAL_EXP_SUM] THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  UNDISCH_TAC `norm(z:complex) <= bd` THEN REAL_ARITH_TAC);;

(* A finite Dirichlet sum with nonnegative coefficients that is bounded on   *)
(* an interval to the right of 1 is bounded at 1.                            *)

let FIBB_DIRICHLET_SUM_AT_ONE = prove
 (`!(t:W->bool) (c:W->real) (nn:W->num) b d.
     FINITE t /\ (!q. q IN t ==> &0 <= c q /\ 1 <= nn q) /\ &0 < d /\
     (!x. &1 < x /\ x < &1 + d
          ==> sum t (\q. c q * &(nn q) rpow (--x)) <= b)
     ==> sum t (\q. c q / &(nn q)) <= b + &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pos")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bnd")))) THEN
  ABBREV_TAC `ll = sum t (\q:W. c q * log(&(nn q)) / &(nn q))` THEN
  SUBGOAL_THEN `&0 <= ll` ASSUME_TAC THENL
   [EXPAND_TAC "ll" THEN MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[] THEN
    X_GEN_TAC `q:W` THEN DISCH_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `q:W`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(ll + &1) /\ inv(ll + &1) * ll <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN UNDISCH_TAC `&0 <= ll` THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inv(ll + &1) * (ll + &1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV THEN UNDISCH_TAC `&0 <= ll` THEN
          REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_MUL_LINV THEN
        UNDISCH_TAC `&0 <= ll` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `x0 = &1 + min (d / &2) (inv(ll + &1))` THEN
  SUBGOAL_THEN `&1 < x0 /\ x0 < &1 + d /\ x0 - &1 <= inv(ll + &1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN UNDISCH_TAC `&0 < inv(ll + &1)` THEN
    UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0 - &1) * ll <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(ll + &1) * ll` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "bnd" (MP_TAC o SPEC `x0:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\q:W. c q / &(nn q) -
                 (x0 - &1) * (c q * log(&(nn q)) / &(nn q))) <=
    sum t (\q. c q * &(nn q) rpow (--x0))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:W` THEN DISCH_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `q:W`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &(nn(q:W))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `1 <= nn(q:W)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(nn(q:W)) rpow (--x0) =
      inv(&(nn q)) * exp(--(x0 - &1) * log(&(nn q)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `--x0 = -- &1 + --(x0 - &1)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_ADD] THEN BINOP_TAC THENL
       [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1];
        ASM_REWRITE_TAC[rpow]];
      ALL_TAC] THEN
    MP_TAC(SPEC `--(x0 - &1) * log(&(nn(q:W)))` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `&0 <= c(q:W) * inv(&(nn q))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `c(q:W) / &(nn q) - (x0 - &1) * (c q * log(&(nn q)) / &(nn q)) =
      (c q * inv(&(nn q))) * (&1 + --(x0 - &1) * log(&(nn q))) /\
      c q * inv(&(nn q)) * exp(--(x0 - &1) * log(&(nn q))) =
      (c q * inv(&(nn q))) * exp(--(x0 - &1) * log(&(nn q)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[real_div] THEN CONJ_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN
  UNDISCH_TAC `(x0 - &1) * ll <= &1` THEN REAL_ARITH_TAC);;

let FIBB_RPOW_NEG_UNIT_INTERVAL = prove
 (`!n x. 2 <= n /\ &1 < x ==> &0 <= &n rpow (--x) /\ &n rpow (--x) < &1`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
    MP_TAC(ISPECL [`--x:real`; `&0:real`; `&n:real`] RPOW_MONO_LT) THEN
    REWRITE_TAC[RPOW_POW; real_pow] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `2 <= n` THEN ARITH_TAC;
      UNDISCH_TAC `&1 < x` THEN REAL_ARITH_TAC]]);;

(* The factor of an eigensystem with unitary parameters with itself, at a    *)
(* prime outside the exceptional set and a real point beyond 1.              *)

let FIBB_UNITARY_FACTOR_FACTS = prove
 (`!(k:A ring) (a:(A->bool)->complex) (b:(A->bool)->complex) t0 P x.
     number_field k /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN t0)
          ==> ?al be. norm al = &1 /\ norm be = &1 /\
                      a P = al + be /\ b P = al * be) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     ~(P IN t0) /\ &1 < x
     ==> real(cbd_rs_factor (a P) (b P) (a P) (b P)
               (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--x)))) /\
         exp(norm(a P) pow 2 *
             &(ideal_norm (ring_of_integers k) P) rpow (--x)) <=
         Re(cbd_rs_factor (a P) (b P) (a P) (b P)
              (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--x)))) /\
         &0 <= norm(a P) pow 2 *
               &(ideal_norm (ring_of_integers k) P) rpow (--x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uni")
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "uni" (MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:complex` (X_CHOOSE_THEN `be:complex`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`ideal_norm (ring_of_integers k) (P:A->bool)`; `x:real`]
    FIBB_RPOW_NEG_UNIT_INTERVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`al:complex`; `be:complex`;
    `&(ideal_norm (ring_of_integers k) (P:A->bool)) rpow (--x)`]
   FIBB_RS_FACTOR_SELF_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

(* Bounded sums outside a finite set contradict unbounded sums.              *)

let FIBB_SUMS_UNBOUNDED_CONTRA = prove
 (`!(sp:W->bool) (f:W->real) ex m.
     FINITE ex /\ (!p. &0 <= f p) /\
     (!t. FINITE t /\ t SUBSET {p | p IN sp /\ ~(p IN ex)}
          ==> sum t f <= m)
     ==> ~(!bq. ?t. FINITE t /\ (!p. p IN t ==> p IN sp) /\ bq < sum t f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pos")
    (LABEL_TAC "fin"))) THEN
  DISCH_THEN(MP_TAC o SPEC `m + sum ex (f:W->real)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:W->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "big")))) THEN
  USE_THEN "fin" (MP_TAC o SPEC `t DIFF ex:W->bool`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `p:W` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:W->bool`; `(t DIFF ex) UNION ex:W->bool`; `f:W->real`]
    SUM_SUBSET_SIMPLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_DIFF];
      SET_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:W->real`; `t DIFF ex:W->bool`; `ex:W->bool`]
    SUM_UNION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF]; ASM_REWRITE_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "big" MP_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The Rankin-Selberg product of an eigensystem with unitary parameters and  *)
(* divergent norm sums with itself is unbounded near 1.                      *)
(* ========================================================================= *)

let FIB_SELF_PRODUCT_UNBOUNDED = prove
 (`!(k:A ring) (a:(A->bool)->complex) (b:(A->bool)->complex).
     number_field k /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a P = al + be /\ b P = al * be) /\
     (!bq. ?t. FINITE t /\
               (!P. P IN t
                    ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
               bq < sum t (\P. norm(a P) pow 2 /
                               &(ideal_norm (ring_of_integers k) P)))
     ==> ~((?s' bd d.
              FINITE s' /\ &0 < d /\
              !x. &1 < x /\ x < &1 + d
                  ==> ?z. ((\P. cbd_rs_factor (a P) (b P) (a P) (b P)
                                  (Cx(&(ideal_norm (ring_of_integers k) P)
                                      rpow (--(x))))) family_products z)
                          {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(P IN s')} /\
                          norm z <= bd))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t0:(A->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uni")))
   (LABEL_TAC "div"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s':(A->bool)->bool` (X_CHOOSE_THEN `bd:real`
   (X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bdd")))))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC] (BETA_RULE(ISPECL
   [`{P:A->bool | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `\P:A->bool. ideal_norm (ring_of_integers (k:A ring)) P`;
    `s':(A->bool)->bool`; `s' UNION t0:(A->bool)->bool`; `bd:real`;
    `d:real`] FIBB_PRODUCTS_REMOVE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd1:real` (X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bd1"))))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC] (BETA_RULE(ISPECL
   [`{P:A->bool | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`;
    `\P:A->bool. norm((a:(A->bool)->complex) P) pow 2 /
                 &(ideal_norm (ring_of_integers (k:A ring)) P)`;
    `s' UNION t0:(A->bool)->bool`; `(bd1 - &1) + &1`]
   FIBB_SUMS_UNBOUNDED_CONTRA))) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`t:(A->bool)->bool`;
    `\P:A->bool. norm((a:(A->bool)->complex) P) pow 2`;
    `\P:A->bool. ideal_norm (ring_of_integers (k:A ring)) P`;
    `bd1 - &1`; `d1:real`] FIBB_DIRICHLET_SUM_AT_ONE)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "bd1" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`{P:A->bool | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\ ~(P IN s' UNION t0)}`;
    `\P:A->bool. norm((a:(A->bool)->complex) P) pow 2 *
                 &(ideal_norm (ring_of_integers (k:A ring)) P) rpow (--x)`;
    `\P:A->bool. cbd_rs_factor (a P) (b P) (a P) (b P)
                   (Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)
                       rpow (--x)))`;
    `bd1:real`; `z:complex`; `t:(A->bool)->bool`]
   FIBB_PRODUCTS_PARTIAL_SUM)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC FIBB_UNITARY_FACTOR_FACTS THEN
  EXISTS_TAC `t0:(A->bool)->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The product of the factors of the twists by the powers of a primitive     *)
(* root of unity of prime order.                                             *)
(* ========================================================================= *)

let FIBB_CPRODUCT_ONE_SUB_PRIMITIVE_ROOT = prove
 (`!n om c.
     prime n /\ om pow n = Cx(&1) /\ ~(om = Cx(&1))
     ==> cproduct {j | j < n} (\j. Cx(&1) - om pow j * c) =
         Cx(&1) - c pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 <= n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(om = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Cx(&0) pow n = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group complex_ring`; `om:complex`; `n:num`]
    GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM;
                  GROUP_POW_UNIT_GROUP_COMPLEX_RING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (om:complex) pow i = om pow j ==> i = j`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`unit_group complex_ring`; `om:complex`; `i:num`;
                   `j:num`] GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM;
                    GROUP_POW_UNIT_GROUP_COMPLEX_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z pow n = Cx(&1)} = IMAGE (\j. om pow j) {j | j < n}`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE];
      MP_TAC(ISPECL [`\j:num. (om:complex) pow j`; `{j:num | j < n}`]
        CARD_IMAGE_INJ) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:complex`] CPRODUCT_ONE_SUB_ROOTS_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`\j:num. (om:complex) pow j`; `\z:complex. Cx(&1) - z * c`;
                 `{j:num | j < n}`] CPRODUCT_IMAGE) THEN
  REWRITE_TAC[IN_ELIM_THM; o_DEF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let FIBB_RS_FACTOR_TWIST_PRODUCT = prove
 (`!n om x1 y1 x2 y2 w.
     prime n /\ om pow n = Cx(&1) /\ ~(om = Cx(&1))
     ==> cproduct {j | j < n}
           (\j. cbd_rs_factor (om pow j * (x1 + y1))
                              (om pow (2 * j) * (x1 * y1))
                              (x2 + y2) (x2 * y2) w) =
         cbd_rs_factor (x1 pow n + y1 pow n) (x1 pow n * y1 pow n)
                       (x2 pow n + y2 pow n) (x2 pow n * y2 pow n)
                       (w pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. cbd_rs_factor (om pow j * (x1 + y1)) (om pow (2 * j) * (x1 * y1))
                      (x2 + y2) (x2 * y2) w =
        inv((Cx(&1) - om pow j * (x1 * cnj x2 * w)) *
            (Cx(&1) - om pow j * (x1 * cnj y2 * w)) *
            (Cx(&1) - om pow j * (y1 * cnj x2 * w)) *
            (Cx(&1) - om pow j * (y1 * cnj y2 * w)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(om:complex) pow j * (x1 + y1) = om pow j * x1 + om pow j * y1 /\
      om pow (2 * j) * (x1 * y1) = (om pow j * x1) * (om pow j * y1:complex)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[FIBB_RS_FACTOR_PARAMS] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[FIBB_RS_FACTOR_PARAMS] THEN
  SIMP_TAC[CPRODUCT_INV; CPRODUCT_MUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[FIBB_CPRODUCT_ONE_SUB_PRIMITIVE_ROOT] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; CNJ_POW]);;

(* ========================================================================= *)
(* The primes above an unramified prime in a Galois extension of prime       *)
(* degree: all of residue degree 1 and as many as the degree, or one prime   *)
(* of residue degree the degree.                                             *)
(* ========================================================================= *)

let FIBB_PRIME_FACTOR = prove
 (`!c f n. prime n /\ c * f = n /\ ~(f = 1) ==> f = n /\ c = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `f:num = n` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `f:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `c:num` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:num`; `1`; `n:num`] EQ_MULT_RCANCEL) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES]);;

let FIBB_FIBRE_SPLIT_OR_INERT = prove
 (`!(k:A ring) (l:B ring) h P.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     unramified (ring_of_integers k,ring_of_integers l) h P
     ==> FINITE(prime_fibre (k,l) h P) /\
         ((!Q. Q IN prime_fibre (k,l) h P
               ==> residue_degree (ring_of_integers k,ring_of_integers l)
                                  h Q = 1)
          ==> CARD(prime_fibre (k,l) h P) = extension_degree(k,l) h) /\
         (~(!Q. Q IN prime_fibre (k,l) h P
                ==> residue_degree (ring_of_integers k,ring_of_integers l)
                                   h Q = 1)
          ==> ?Q0. prime_fibre (k,l) h P = {Q0} /\
                   residue_degree (ring_of_integers k,ring_of_integers l)
                                  h Q0 = extension_degree(k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[prime_fibre] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ABBREV_TAC
   `fb = {Q:B->bool | prime_ideal (ring_of_integers l) Q /\
                      IMAGE (h:A->B) P SUBSET Q}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q:B->bool.
      Q IN fb
      ==> CARD(fb:(B->bool)->bool) *
          residue_degree (ring_of_integers k,ring_of_integers l)
                         (h:A->B) Q =
          extension_degree (k,l) h`
  (LABEL_TAC "efg") THENL
   [X_GEN_TAC `Q:B->bool` THEN EXPAND_TAC "fb" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o
      GEN_REWRITE_RULE I [unramified]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `Q:B->bool`) THEN
    REMOVE_THEN "efg" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Q0:B->bool` THEN
  USE_THEN "efg" (MP_TAC o SPEC `Q0:B->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL
   [`CARD(fb:(B->bool)->bool)`;
    `residue_degree (ring_of_integers k,ring_of_integers l)
                    (h:A->B) Q0`;
    `extension_degree (k:A ring,l:B ring) h`] FIBB_PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(fb:(B->bool)->bool) HAS_SIZE 1` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:B->bool` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `(Q0:B->bool) IN {Q1}` THEN REWRITE_TAC[IN_SING] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ========================================================================= *)
(* The local identity: the product over j of the factors of the twists by    *)
(* the j-th powers of the Artin character against a second table with the    *)
(* same base change is the product over the primes above of the factors of   *)
(* the base change with itself.                                              *)
(* ========================================================================= *)

let FIBB_RPOW_EXP = prove
 (`!m n y. &(m EXP n) rpow y = (&m rpow y) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let FIBB_TWIST_LOCAL = prove
 (`!(k:A ring) (l:B ring) h om (a:(A->bool)->complex) b a' b'
    (AL:(B->bool)->complex) BL P x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     unramified (ring_of_integers k,ring_of_integers l) h P /\
     om pow (extension_degree (k,l) h) = Cx(&1) /\
     (om = Cx(&1) <=>
      !Q. Q IN prime_fibre (k,l) h P
          ==> residue_degree (ring_of_integers k,ring_of_integers l) h Q =
              1) /\
     (?al be. a P = al + be /\ b P = al * be) /\
     (?al be. a' P = al + be /\ b' P = al * be) /\
     (!Q. Q IN prime_fibre (k,l) h P
          ==> AL Q = satake_pow complex_ring
                       (residue_degree
                          (ring_of_integers k,ring_of_integers l) h Q)
                       (a P) (b P) /\
              BL Q = (b P) pow
                     (residue_degree
                        (ring_of_integers k,ring_of_integers l) h Q) /\
              AL Q = satake_pow complex_ring
                       (residue_degree
                          (ring_of_integers k,ring_of_integers l) h Q)
                       (a' P) (b' P) /\
              BL Q = (b' P) pow
                     (residue_degree
                        (ring_of_integers k,ring_of_integers l) h Q))
     ==> cproduct {j | j < extension_degree (k,l) h}
           (\j. cbd_rs_factor (om pow j * a P) (om pow (2 * j) * b P)
                  (a' P) (b' P)
                  (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--x)))) =
         cproduct (prime_fibre (k,l) h P)
           (\Q. cbd_rs_factor (AL Q) (BL Q) (AL Q) (BL Q)
                  (Cx(&(ideal_norm (ring_of_integers l) Q) rpow (--x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13] ->
        MAP_EVERY ASSUME_TAC [c1;c2;c3;c4;c5;c6;c7;c8;c9] THEN
        LABEL_TAC "split" c10 THEN LABEL_TAC "ab" c11 THEN
        LABEL_TAC "ab'" c12 THEN LABEL_TAC "bc" c13
    | _ -> failwith "FIBB_TWIST_LOCAL: conjuncts") THEN
  SUBGOAL_THEN
   `!Q:B->bool.
      Q IN prime_fibre (k,l) h P
      ==> ideal_norm (ring_of_integers l) Q =
          ideal_norm (ring_of_integers k) (P:A->bool) EXP
          residue_degree (ring_of_integers k,ring_of_integers l)
                         (h:A->B) Q`
  (LABEL_TAC "nrm") THENL
   [REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_IDEAL_NORM_PRIME THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    FIBB_FIBRE_SPLIT_OR_INERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "spl") (LABEL_TAC "inr"))) THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) h` THEN
  ABBREV_TAC `fb = prime_fibre (k:A ring,l:B ring) h P` THEN
  ASM_CASES_TAC `om = Cx(&1)` THENL
   [SUBGOAL_THEN
     `!Q:B->bool.
        Q IN fb
        ==> residue_degree (ring_of_integers k,ring_of_integers l)
                           (h:A->B) Q = 1`
    (LABEL_TAC "rd1") THENL
     [REMOVE_THEN "split" (fun th -> ASM_REWRITE_TAC[GSYM th]); ALL_TAC] THEN
    USE_THEN "spl" MP_TAC THEN
    ANTS_TAC THENL [USE_THEN "rd1" ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
    SIMP_TAC[CPRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `cproduct (fb:(B->bool)->bool)
        (\Q. cbd_rs_factor ((a:(A->bool)->complex) P) (b P) (a' P) (b' P)
               (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "bc" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "rd1" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "nrm" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXP_1; satake_pow; COMPLEX_POW_1] THEN
      DISCH_THEN(fun th -> REWRITE_TAC(map SYM (CONJUNCTS th)));
      ASM_SIMP_TAC[CPRODUCT_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!Q:B->bool.
        Q IN fb
        ==> residue_degree (ring_of_integers k,ring_of_integers l)
                           (h:A->B) Q = 1)`
  ASSUME_TAC THENL
   [REMOVE_THEN "split" (fun th -> ASM_REWRITE_TAC[GSYM th]); ALL_TAC] THEN
  USE_THEN "inr" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  USE_THEN "ab" (X_CHOOSE_THEN `al:complex` (X_CHOOSE_THEN `be:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  USE_THEN "ab'" (X_CHOOSE_THEN `al2:complex` (X_CHOOSE_THEN `be2:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  USE_THEN "bc" (MP_TAC o SPEC `Q0:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  USE_THEN "nrm" (MP_TAC o SPEC `Q0:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CPRODUCT_SING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FIBB_RPOW_EXP; CX_POW; COMPLEX_POW_MUL] THEN
  MP_TAC(ISPECL [`complex_ring`; `al:complex`; `be:complex`; `n:num`]
    SATAKE_POW_ADD_POW) THEN
  MP_TAC(ISPECL [`complex_ring`; `al2:complex`; `be2:complex`; `n:num`]
    SATAKE_POW_ADD_POW) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [e1;e2;e3;e4] ->
        ASM_SIMP_TAC[FIBB_RS_FACTOR_TWIST_PRODUCT] THEN AP_THM_TAC THEN
        (MK_COMB_TAC THENL
          [MK_COMB_TAC THENL
            [MK_COMB_TAC THENL [AP_TERM_TAC; ALL_TAC]; ALL_TAC];
           ALL_TAC]) THENL
        [ACCEPT_TAC(SYM e1); ACCEPT_TAC(SYM e2);
         ACCEPT_TAC(SYM e3); ACCEPT_TAC(SYM e4)]
    | _ -> failwith "FIBB_TWIST_LOCAL: equations"));;

(* ========================================================================= *)
(* Tools for finitely many families: a common positive lower bound, the      *)
(* product of finitely many unordered products, products over subsets.       *)
(* ========================================================================= *)

let FIBB_FINITE_MIN_POS = prove
 (`!n (f:num->real).
     (!j. j < n ==> &0 < f j) ==> ?d. &0 < d /\ !j. j < n ==> d <= f j`,
  INDUCT_TAC THEN GEN_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; LT];
    REWRITE_TAC[LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:num->real`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d (f(n:num))` THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN
    ASM_MESON_TAC[REAL_LE_REFL]]);;

let FIBB_FAMILY_PRODUCTS_CPRODUCT = prove
 (`!(s:W->bool) (f:num->W->complex) z n.
     (!j. j < n ==> ((f j) family_products (z j)) s)
     ==> ((\x. cproduct {j | j < n} (\j. f j x)) family_products
          cproduct {j | j < n} z) s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[LT; EMPTY_GSPEC; CPRODUCT_CLAUSES] THEN
    REWRITE_TAC[family_products; CPRODUCT_1; DIST_REFL] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `{}:W->bool` THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `{j | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LT]; ALL_TAC] THEN
  SIMP_TAC[CPRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL
   [`s:W->bool`; `(f:num->W->complex) n`;
    `\x:W. cproduct {j | j < n} (\j. (f:num->W->complex) j x)`;
    `(z:num->complex) n`; `cproduct {j | j < n} (z:num->complex)`]
   FAMILY_PRODUCTS_MUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let FIBB_PRODUCT_SUBSET_LE = prove
 (`!(f:W->real) s t.
     FINITE t /\ s SUBSET t /\ (!x. x IN t ==> &1 <= f x)
     ==> product s f <= product t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:W->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `t = (s:W->bool) UNION (t DIFF s)` SUBST1_TAC THENL
   [UNDISCH_TAC `(s:W->bool) SUBSET t` THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_UNION; FINITE_DIFF;
               SET_RULE `DISJOINT (s:W->bool) (t DIFF s)`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:W` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> &0 <= y`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(s:W->bool) SUBSET t` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_REWRITE_TAC LAND_CONV
     [GSYM(ISPEC `t DIFF s:W->bool` PRODUCT_ONE)] THEN
    MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF; REAL_POS]]);;

(* ========================================================================= *)
(* The primes of k outside a finite set: the local identity holds and the    *)
(* factors above them are real with the exponential lower bound.             *)
(* ========================================================================= *)

let FIBB_TWISTS_GOOD_PRIMES = prove
 (`!(k:A ring) (l:B ring) h
    (om:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (N:A->bool) a b (N':A->bool) a' b' (NL:B->bool) AL BL.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> om(uniformizer_idele k P) pow (extension_degree (k,l) h) =
                  Cx(&1) /\
                  (om(uniformizer_idele k P) = Cx(&1) <=>
                   !Q. Q IN prime_fibre (k,l) h P
                       ==> residue_degree
                            (ring_of_integers k,ring_of_integers l) h Q =
                           1)) /\
     agrees_away_from_finite l
       (formal_base_change (k,l) h complex_ring (N,a,b)) (NL,AL,BL) /\
     agrees_away_from_finite l
       (formal_base_change (k,l) h complex_ring (N',a',b')) (NL,AL,BL) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a P = al + be /\ b P = al * be) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a' P = al + be /\ b' P = al * be) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          AL P = al + be /\ BL P = al * be)
     ==> ?t0. FINITE t0 /\
              !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN t0)
                  ==> (!x. cproduct {j | j < extension_degree (k,l) h}
                            (\j. cbd_rs_factor
                                   (om(uniformizer_idele k P) pow j * a P)
                                   (om(uniformizer_idele k P) pow (2 * j) *
                                    b P)
                                   (a' P) (b' P)
                                   (Cx(&(ideal_norm (ring_of_integers k) P)
                                       rpow (--x)))) =
                           cproduct (prime_fibre (k,l) h P)
                            (\Q. cbd_rs_factor (AL Q) (BL Q) (AL Q) (BL Q)
                                   (Cx(&(ideal_norm (ring_of_integers l) Q)
                                       rpow (--x))))) /\
                      (!Q x. Q IN prime_fibre (k,l) h P /\ &1 < x
                             ==> real(cbd_rs_factor (AL Q) (BL Q) (AL Q) (BL Q)
                                   (Cx(&(ideal_norm (ring_of_integers l) Q)
                                       rpow (--x)))) /\
                                 exp(norm(AL Q) pow 2 *
                                     &(ideal_norm (ring_of_integers l) Q)
                                     rpow (--x)) <=
                                 Re(cbd_rs_factor (AL Q) (BL Q) (AL Q) (BL Q)
                                   (Cx(&(ideal_norm (ring_of_integers l) Q)
                                       rpow (--x)))) /\
                                 &0 <= norm(AL Q) pow 2 *
                                       &(ideal_norm (ring_of_integers l) Q)
                                       rpow (--x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite] THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11] ->
        MAP_EVERY ASSUME_TAC [c1;c2;c3;c4;c5] THEN
        X_CHOOSE_THEN `tom:(A->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "om")) c6 THEN
        X_CHOOSE_THEN `t1:(B->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc1")) c7 THEN
        X_CHOOSE_THEN `t2:(B->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc2")) c8 THEN
        X_CHOOSE_THEN `ta:(A->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ua")) c9 THEN
        X_CHOOSE_THEN `ta':(A->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ua'")) c10 THEN
        X_CHOOSE_THEN `tl:(B->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ul")) c11
    | _ -> failwith "FIBB_TWISTS_GOOD_PRIMES: conjuncts") THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  EXISTS_TAC
   `tom UNION ta UNION ta' UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~unramified (ring_of_integers k,ring_of_integers l) (h:A->B) P}
    UNION
    IMAGE (\Q:B->bool. {x | x IN ring_carrier(ring_of_integers k) /\
                            (h:A->B) x IN Q})
          (t1 UNION t2 UNION tl)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_RAMIFIED]; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `unramified (ring_of_integers k,ring_of_integers l) (h:A->B) P`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) &&
      can (find_term (fun t ->
             is_const t && fst(dest_const t) = "unramified")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool.
      Q IN prime_fibre (k,l) h P
      ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q} =
          P /\
          ~(Q IN t1) /\ ~(Q IN t2) /\ ~(Q IN tl)`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q} = P`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM IN_UNION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:A->bool) IN
      IMAGE (\Q:B->bool. {x | x IN ring_carrier(ring_of_integers k) /\
                              (h:A->B) x IN Q})
            (t1 UNION t2 UNION tl)`
     (fun th -> FIRST_ASSUM(fun nth -> ACCEPT_TAC(MP (NOT_ELIM nth) th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Q:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al be. (a:(A->bool)->complex) P = al + be /\ b P = al * be`
  ASSUME_TAC THENL
   [USE_THEN "ua" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al be. (a':(A->bool)->complex) P = al + be /\ b' P = al * be`
  ASSUME_TAC THENL
   [USE_THEN "ua'" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  USE_THEN "om" (MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `(om:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       (uniformizer_idele k (P:A->bool))`;
      `a:(A->bool)->complex`; `b:(A->bool)->complex`;
      `a':(A->bool)->complex`; `b':(A->bool)->complex`;
      `AL:(B->bool)->complex`; `BL:(B->bool)->complex`; `P:A->bool`;
      `x:real`] FIBB_TWIST_LOCAL) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "fib" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "bc1" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "bc2" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`Q:B->bool`; `x:real`] THEN STRIP_TAC THEN
    USE_THEN "fib" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC FIBB_UNITARY_FACTOR_FACTS THEN
    EXISTS_TAC `tl:(B->bool)->bool` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Choice functions on an initial segment; a product over a fibre against a  *)
(* partial sum of exponents.                                                 *)
(* ========================================================================= *)

let FIBB_SKOLEM_LT_1 = prove
 (`!n (PP:num->W->bool).
     (!j. j < n ==> ?x. PP j x) ==> ?f. !j. j < n ==> PP j (f j)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN ACCEPT_TAC);;

let FIBB_SKOLEM_LT_2 = prove
 (`!n (PP:num->W->R->bool).
     (!j. j < n ==> ?x y. PP j x y)
     ==> ?f1 f2. !j. j < n ==> PP j (f1 j) (f2 j)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN ACCEPT_TAC);;

let FIBB_SKOLEM_LT_3 = prove
 (`!n (PP:num->W->R->M->bool).
     (!j. j < n ==> ?x y z. PP j x y z)
     ==> ?f1 f2 f3. !j. j < n ==> PP j (f1 j) (f2 j) (f3 j)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN ACCEPT_TAC);;

let FIBB_FIBRE_PRODUCT_LOWER = prove
 (`!(fbp:R->bool) (gx:R->complex) (wq:R->real) tqp.
     FINITE fbp /\ tqp SUBSET fbp /\
     (!q. q IN fbp ==> real(gx q) /\ exp(wq q) <= Re(gx q) /\ &0 <= wq q)
     ==> real(cproduct fbp gx) /\
         exp(sum tqp wq) <= Re(cproduct fbp gx) /\
         &0 <= sum tqp wq`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "gf"))) THEN
  SUBGOAL_THEN `FINITE(tqp:R->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:R. q IN tqp ==> q IN fbp` (LABEL_TAC "sub") THENL
   [UNDISCH_TAC `(tqp:R->bool) SUBSET fbp` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct fbp (gx:R->complex) = Cx(product fbp (\q. Re(gx q)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CX_PRODUCT] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `q:R` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "gf" (MP_TAC o SPEC `q:R`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[REAL] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[REAL_CX; RE_CX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_SUM] THEN
    TRANS_TAC REAL_LE_TRANS `product tqp (\q:R. Re(gx q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
      X_GEN_TAC `q:R` THEN DISCH_TAC THEN
      USE_THEN "gf" (MP_TAC o SPEC `q:R`) THEN
      ANTS_TAC THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[]];
      MATCH_MP_TAC FIBB_PRODUCT_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `q:R` THEN DISCH_TAC THEN
      USE_THEN "gf" (MP_TAC o SPEC `q:R`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(SPEC `(wq:R->real) q` REAL_EXP_LE_X) THEN REAL_ARITH_TAC];
    MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `q:R` THEN DISCH_TAC THEN
    USE_THEN "gf" (MP_TAC o SPEC `q:R`) THEN
    ANTS_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]]]);;

(* ========================================================================= *)
(* The abstract core: finitely many bounded products over one index set      *)
(* whose pointwise product is a product over fibres of real factors with     *)
(* exponential lower bounds give bounded sums over the fibred index set.     *)
(* ========================================================================= *)

let FIBB_FIBRED_SUMS_BOUNDED = prove
 (`!(sp:W->bool) (nn:W->num) (n:num) (A1:num->W->complex) B1
    (A2:W->complex) B2 t0 (fb:W->R->bool) (gf:R->real->complex)
    (ctr:R->W) (c:R->real) (mm:R->num).
     (!p. p IN sp ==> 2 <= nn p) /\ FINITE t0 /\
     (!j. j < n
          ==> ?s' bd d.
                FINITE s' /\ &0 < d /\
                !x. &1 < x /\ x < &1 + d
                    ==> ?z. ((\p. cbd_rs_factor (A1 j p) (B1 j p)
                                    (A2 p) (B2 p)
                                    (Cx(&(nn p) rpow (--x))))
                             family_products z)
                            {p | p IN sp /\ ~(p IN s')} /\
                            norm z <= bd) /\
     (!p. p IN sp /\ ~(p IN t0)
          ==> FINITE(fb p) /\
              (!x. cproduct {j | j < n}
                     (\j. cbd_rs_factor (A1 j p) (B1 j p) (A2 p) (B2 p)
                            (Cx(&(nn p) rpow (--x)))) =
                   cproduct (fb p) (\q. gf q x)) /\
              (!q x. q IN fb p /\ &1 < x
                     ==> real(gf q x) /\
                         exp(c q * &(mm q) rpow (--x)) <= Re(gf q x) /\
                         &0 <= c q * &(mm q) rpow (--x)))
     ==> ?tt m.
           FINITE tt /\ t0 SUBSET tt /\
           !tq. FINITE tq /\
                (!q. q IN tq
                     ==> ctr q IN sp /\ ~(ctr q IN tt) /\ q IN fb(ctr q) /\
                         &0 <= c q /\ 1 <= mm q)
                ==> sum tq (\q. c q / &(mm q)) <= m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FIBB_SKOLEM_LT_3)
     (LABEL_TAC "loc")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `sj:num->W->bool` (X_CHOOSE_THEN `bdj:num->real`
   (X_CHOOSE_THEN `dj:num->real` (LABEL_TAC "bnd")))) THEN
  SUBGOAL_THEN
   `FINITE(t0 UNION UNIONS {(sj:num->W->bool) j | j < n}) /\
    t0 SUBSET t0 UNION UNIONS {(sj:num->W->bool) j | j < n} /\
    !j. j < n
        ==> sj j SUBSET t0 UNION UNIONS {(sj:num->W->bool) j | j < n}`
  MP_TAC THENL
   [REWRITE_TAC[FINITE_UNION; FINITE_UNIONS; SUBSET_UNION;
                FORALL_IN_GSPEC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "bnd" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `tt = t0 UNION UNIONS {(sj:num->W->bool) j | j < n}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ?bd' d'.
              &0 < d' /\ d' <= (dj:num->real) j /\
              !x. &1 < x /\ x < &1 + d'
                  ==> ?z. ((\p:W. cbd_rs_factor (A1 j p) (B1 j p)
                                    (A2 p) (B2 p)
                                    (Cx(&(nn p) rpow (--x))))
                           family_products z)
                          {p | p IN sp /\ ~(p IN tt)} /\
                          norm z <= bd'`
  (MP_TAC o MATCH_MP FIBB_SKOLEM_LT_2) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "bnd" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC FIBB_PRODUCTS_REMOVE THEN
    MAP_EVERY EXISTS_TAC [`(sj:num->W->bool) j`; `(bdj:num->real) j`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bj:num->real` (X_CHOOSE_THEN `ej:num->real`
    (LABEL_TAC "rem"))) THEN
  MP_TAC(ISPECL [`n:num`; `ej:num->real`] FIBB_FINITE_MIN_POS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "rem" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ds"))) THEN
  MAP_EVERY EXISTS_TAC
   [`tt:W->bool`; `(product {j | j < n} (bj:num->real) - &1) + &1`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `tq:R->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq")) THEN
  MATCH_MP_TAC FIBB_DIRICHLET_SUM_AT_ONE THEN EXISTS_TAC `ds:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:R` THEN DISCH_TAC THEN
    USE_THEN "tq" (MP_TAC o SPEC `q:R`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ?z. ((\p:W. cbd_rs_factor (A1 j p) (B1 j p) (A2 p) (B2 p)
                          (Cx(&(nn p) rpow (--x))))
                 family_products z)
                {p | p IN sp /\ ~(p IN tt)} /\
                norm z <= (bj:num->real) j`
  (MP_TAC o MATCH_MP FIBB_SKOLEM_LT_1) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "rem" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ds" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `x < &1 + ds` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zf:num->complex` (LABEL_TAC "zf")) THEN
  MP_TAC(ISPECL
   [`{p:W | p IN sp /\ ~(p IN tt)}`;
    `\(j:num) (p:W). cbd_rs_factor (A1 j p) (B1 j p) (A2 p) (B2 p)
                       (Cx(&(nn p) rpow (--x)))`;
    `zf:num->complex`; `n:num`] FIBB_FAMILY_PRODUCTS_CPRODUCT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zf" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ctr:R->W`; `\q:R. c q * &(mm q) rpow (--x)`; `tq:R->bool`]
    SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`{p:W | p IN sp /\ ~(p IN tt)}`;
    `\p:W. sum {q:R | q IN tq /\ ctr q = p}
               (\q. c q * &(mm q) rpow (--x))`;
    `\p:W. cproduct ((fb:W->R->bool) p) (\q. (gf:R->real->complex) q x)`;
    `product {j | j < n} (bj:num->real)`;
    `cproduct {j | j < n} (zf:num->complex)`;
    `IMAGE (ctr:R->W) tq`] FIBB_PRODUCTS_PARTIAL_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:W` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:W`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((p:W) IN tt)` THEN
      UNDISCH_TAC `(t0:W->bool) SUBSET tt` THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "id") (LABEL_TAC "gfa"))) THEN
    MATCH_MP_TAC FIBB_FIBRE_PRODUCT_LOWER THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `q:R` THEN
      STRIP_TAC THEN USE_THEN "tq" (MP_TAC o SPEC `q:R`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `q:R` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "gfa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC(INST_TYPE [`:W`,`:A`] FAMILY_PRODUCTS_EQ) THEN
    EXISTS_TAC
     `\p:W. cproduct {j:num | j < n}
              (\j. cbd_rs_factor (A1 j p) (B1 j p) (A2 p) (B2 p)
                     (Cx(&(nn p) rpow (--x))))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:W` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:W`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((p:W) IN tt)` THEN
      UNDISCH_TAC `(t0:W->bool) SUBSET tt` THEN SET_TAC[];
      SIMP_TAC[]];
    SIMP_TAC[NORM_CPRODUCT; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC PRODUCT_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; NORM_POS_LE] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zf" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `q:R` THEN DISCH_TAC THEN
    USE_THEN "tq" (MP_TAC o SPEC `q:R`) THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The products of the twists of a table against a second table with the     *)
(* same base change cannot all be bounded near 1.                            *)
(* ========================================================================= *)

let FIBB_CONTRACTION_PRIME = prove
 (`!(k:A ring) (l:B ring) h Q.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
     ==> prime_ideal (ring_of_integers k)
           {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} /\
         ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} =
           {ring_0 k}) /\
         IMAGE h {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}
         SUBSET Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let FIB_TWISTS_UNBOUNDED = prove
 (`!(k:A ring) (l:B ring) h sg om N a b N' a' b' NL AL BL.
     cbd_cyclic_extension (k,l) h sg /\
     finite_order_hecke_character k om /\
     (!z. ring_unit (adele_ring l) z
          ==> om(idelic_norm (k,l) h z) = Cx(&1)) /\
     (real_infinite_places k = {}
      ==> !z. ring_unit (adele_ring k) z /\
              SND z = ring_1(finite_adele_ring(ring_of_integers k))
              ==> om z = Cx(&1)) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> om(uniformizer_idele k P) pow (extension_degree (k,l) h) =
                  Cx(&1) /\
                  (om(uniformizer_idele k P) = Cx(&1) <=>
                   !Q. Q IN prime_fibre (k,l) h P
                       ==> residue_degree
                            (ring_of_integers k,ring_of_integers l) h Q =
                           1)) /\
     agrees_away_from_finite l
       (formal_base_change (k,l) h complex_ring (N,a,b)) (NL,AL,BL) /\
     agrees_away_from_finite l
       (formal_base_change (k,l) h complex_ring (N',a',b')) (NL,AL,BL) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a P = al + be /\ b P = al * be) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a' P = al + be /\ b' P = al * be) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          AL P = al + be /\ BL P = al * be) /\
     (!bq. ?t. FINITE t /\
               (!P. P IN t
                    ==> prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l})) /\
               bq < sum t (\P. norm(AL P) pow 2 /
                               &(ideal_norm (ring_of_integers l) P)))
     ==> ~(!j. j < extension_degree (k,l) h
               ==> ?s' bd d.
                     FINITE s' /\ &0 < d /\
                     !x. &1 < x /\ x < &1 + d
                         ==> ?z. ((\P. cbd_rs_factor
                                         (om(uniformizer_idele k P) pow j *
                                          a P)
                                         (om(uniformizer_idele k P) pow
                                          (2 * j) * b P)
                                         (a' P) (b' P)
                                         (Cx(&(ideal_norm
                                                (ring_of_integers k) P)
                                             rpow (--x))))
                                  family_products z)
                                 {P | prime_ideal (ring_of_integers k) P /\
                                      ~(P = {ring_0 k}) /\ ~(P IN s')} /\
                                 norm z <= bd)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11] ->
        let cs = CONJUNCTS(REWRITE_RULE[cbd_cyclic_extension] c1) in
        let hy = end_itlist CONJ
          [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs;
           c5; c6; c7; c8; c9; c10] in
        MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs] THEN
        X_CHOOSE_THEN `t0:(A->bool)->bool`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "good"))
          (MATCH_MP FIBB_TWISTS_GOOD_PRIMES hy) THEN
        LABEL_TAC "div" c11
    | _ -> failwith "FIB_TWISTS_UNBOUNDED: conjuncts") THEN
  DISCH_THEN(LABEL_TAC "bnd") THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC] (BETA_RULE(ISPECL
   [`{P:A->bool | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`;
    `\P:A->bool. ideal_norm (ring_of_integers (k:A ring)) P`;
    `extension_degree (k:A ring,l:B ring) h`;
    `\(j:num) (P:A->bool).
        (om:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (uniformizer_idele k P) pow j * (a:(A->bool)->complex) P`;
    `\(j:num) (P:A->bool).
        (om:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (uniformizer_idele k P) pow (2 * j) * (b:(A->bool)->complex) P`;
    `a':(A->bool)->complex`; `b':(A->bool)->complex`;
    `t0:(A->bool)->bool`;
    `\P:A->bool. prime_fibre (k:A ring,l:B ring) h P`;
    `\(Q:B->bool) (x:real).
        cbd_rs_factor ((AL:(B->bool)->complex) Q) (BL Q) (AL Q) (BL Q)
          (Cx(&(ideal_norm (ring_of_integers (l:B ring)) Q) rpow (--x)))`;
    `\Q:B->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                      (h:A->B) x IN Q}`;
    `\Q:B->bool. norm((AL:(B->bool)->complex) Q) pow 2`;
    `\Q:B->bool. ideal_norm (ring_of_integers (l:B ring)) Q`]
   FIBB_FIBRED_SUMS_BOUNDED))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "bnd" ACCEPT_TAC;
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      USE_THEN "good" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime_fibre] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:(A->bool)->bool` (X_CHOOSE_THEN `m:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sums"))))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM] (BETA_RULE(ISPECL
   [`{Q:B->bool | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}`;
    `\Q:B->bool. norm((AL:(B->bool)->complex) Q) pow 2 /
                 &(ideal_norm (ring_of_integers (l:B ring)) Q)`;
    `{Q:B->bool | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                  {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                       (h:A->B) x IN Q} IN tt}`;
    `m:real`] FIBB_SUMS_UNBOUNDED_CONTRA))) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\P:A->bool.
                       {Q:B->bool | prime_ideal (ring_of_integers l) Q /\
                                    IMAGE (h:A->B) P SUBSET Q})
                    {P | P IN tt /\ prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `tt:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
        SET_TAC[];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
          NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      EXISTS_TAC
       `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN Q}` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
        FIBB_CONTRACTION_PRIME) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET]];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `tq:(B->bool)->bool` THEN STRIP_TAC THEN
  USE_THEN "sums" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool` o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    FIBB_CONTRACTION_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM; REAL_LE_POW_2] THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC);;

(* ========================================================================= *)
(* The K-type of a spherical class space.                                    *)
(* ========================================================================= *)

let FIBB_ROW_ISOMETRY_CNJ = prove
 (`!p q r t.
     complex_row_isometry (ring_mat2 p q r t)
     ==> complex_row_isometry (ring_mat2 (cnj p) (cnj q) (cnj r) (cnj t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cnj x`; `cnj y`]) THEN
    REWRITE_TAC[COMPLEX_NORM_CNJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_NORM_CNJ] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ]]);;

let FIBB_ROW_ISOMETRY_ID = prove
 (`complex_row_isometry (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))`,
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_MUL_LID;
              COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let FIBB_ARCH_INCL_FACTS = prove
 (`!(k:A ring) w p q r t.
     real_infinite_places k = {} /\ w IN infinite_places k /\
     complex_row_isometry (ring_mat2 p q r t) /\
     ring_matrix_det complex_ring (ring_mat2 p q r t) = Cx(&1)
     ==> ring_matrix_map FST (arch_gl_incl_at k w (ring_mat2 p q r t)) IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         arch_gl_embedding k
           (ring_matrix_map FST (arch_gl_incl_at k w (ring_mat2 p q r t))) =
         arch_gl_incl_at k w (ring_mat2 p q r t) /\
         (!e. e IN complex_embeddings k
              ==> complex_row_isometry
                   ((lambda i j.
                       ((ring_matrix_map FST
                          (arch_gl_incl_at k w (ring_mat2 p q r t)))$i$j) e)
                    :complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM; NOT_IN_EMPTY];
    GEN_REWRITE_TAC BINOP_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    REWRITE_TAC[arch_gl_embedding; arch_gl_incl_at; ring_matrix_map] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; FST];
    ALL_TAC] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((lambda i j.
        ((ring_matrix_map FST
           (arch_gl_incl_at k w (ring_mat2 p q r t)))$i$j) (e:A->complex))
     :complex^2^2) =
    if e = infinite_place_embedding k w then ring_mat2 p q r t
    else if e = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k w)
         then ring_mat2 (cnj p) (cnj q) (cnj r) (cnj t)
         else ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`
  SUBST1_TAC THENL
   [ALL_TAC;
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[FIBB_ROW_ISOMETRY_CNJ; FIBB_ROW_ISOMETRY_ID]] THEN
  ASM_CASES_TAC `(e:A->complex) = infinite_place_embedding k w` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(e:A->complex) =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[];
      ASM_REWRITE_TAC[]]] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[arch_gl_incl_at; ring_matrix_map] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; FST; RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[RESTRICTION; ARITH_EQ]);;

(* A member of a class space vanishes off GL2 of the adeles; a member of a   *)
(* spherical class space over a field without real place is right invariant  *)
(* under the row isometries of determinant 1 at every infinite place.        *)

let FIBB_MEMBER_OFF_GL = prove
 (`!(k:A ring) s0 xc U s chis tb f gx.
     f IN cbd_class_space k s0 xc U s chis tb /\
     ~(gx IN group_carrier(general_linear_group(adele_ring k)))
     ==> f gx = Cx(&0)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o el 3 o CONJUNCTS o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let FIBB_MEMBER_ARCH_INCL = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f w m gx.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
     f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) /\
     w IN infinite_places k /\ complex_row_isometry m /\
     ring_matrix_det complex_ring m = Cx(&1) /\
     gx IN group_carrier(general_linear_group(adele_ring k))
     ==> f(ring_matrix_mul (adele_ring k) gx (arch_gl_incl_at k w m)) =
         f gx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?p q r t. (m:complex^2^2) = ring_mat2 p q r t`
   (FIBB_CHOOSE ["p"; "q"; "r"; "t"] SUBST_ALL_TAC)
  THENL [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `p:complex`; `q:complex`;
                `r:complex`; `t:complex`] FIBB_ARCH_INCL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  W(fun gl -> let v = fibb_fv gl in
    MP_TAC(SPECL
     [v "k"; v "alpha"; v "beta"; v "s0"; v "xc"; v "U"; v "s"; v "N";
      v "a"; v "b"; v "chi"; v "ac"; v "f"; v "gx";
      `ring_matrix_map FST
         (arch_gl_incl_at (k:A ring) w (ring_mat2 p q r t))`]
     RS_MEMBER_SPHERICAL)) THEN
  ASM_REWRITE_TAC[]);;

let FIB_CLASS_SPACE_KTYPE = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac)
     ==> cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) SUBSET
         {(\gx. Cx(&0))} \/
         cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) =
         cbd_class_space k s0 xc U s (cbd_ktypes k)
           ((N,a,b),cbd_weight_type k (&0),ac)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `cbd_class_space (k:A ring) s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac)
    SUBSET {(\gx. Cx(&0))}` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [SUBSET]) THEN
  REWRITE_TAC[IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(FIBB_CHOOSE ["f0"] (CONJUNCTS_THEN2 (LABEL_TAC "f0")
    (MP_TAC o REWRITE_RULE[FUN_EQ_THM; NOT_FORALL_THM]))) THEN
  DISCH_THEN(FIBB_CHOOSE ["g0"] (LABEL_TAC "nz")) THEN
  SUBGOAL_THEN
   `(g0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIBB_MEMBER_OFF_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w m. w IN infinite_places (k:A ring) /\ complex_row_isometry m /\
          ring_matrix_det complex_ring m = Cx(&1)
          ==> (chi:(A->real)->complex^2^2->complex) w m = Cx(&1)`
  (LABEL_TAC "chi1") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "f0" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[cbd_class_space; IN_ELIM_THM]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:A->real`) THEN
    ASM_REWRITE_TAC[has_arch_character_at0; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`m:complex^2^2`;
      `g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun gl -> let v = fibb_fv gl in
      MP_TAC(SPECL
       [v "k"; v "alpha"; v "beta"; v "s0"; v "xc"; v "U"; v "s"; v "N";
        v "a"; v "b"; v "chi"; v "ac"; v "f0"; v "w"; v "m"; v "g0"]
       FIBB_MEMBER_ARCH_INCL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nz" MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; cbd_class_space; IN_ELIM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(q <=> q') ==> (p /\ q /\ r <=> p /\ q' /\ r)`) THEN
  MATCH_MP_TAC(MESON[]
   `(!w:A->real. P w ==> (Q w <=> R w))
    ==> ((!w. P w ==> Q w) <=> (!w. P w ==> R w))`) THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[has_arch_character_at0; cbd_weight_type; NOT_IN_EMPTY] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
  STRIP_TAC THEN
  USE_THEN "chi1" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* A class space that is not simple has two members whose translates are     *)
(* orthogonal (FIB_CLASS_SIMPLE_OF_ORTH).                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What the definition of a class space says at once about a member, and of  *)
(* a slab fundamental domain about its points.                               *)
(* ------------------------------------------------------------------------- *)

let FIBB_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc U s chis tb f.
     f IN cbd_class_space k s0 xc U s chis tb
     ==> (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
               ==> f gx = Cx(&0)) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f /\
         (!gx u. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                 u IN U
                 ==> f(ring_matrix_mul (adele_ring k) gx u) = f gx) /\
         is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc f /\
         f IN measure_lp
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                           (adele_topology k)) m) s0) (&2)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
              automorphic_function; is_ls_xi_function] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let FIBB_MEMBER_ARCH_CONV = prove
 (`!(k:A ring) s0 xc U s chis ev chi ac f fa gx.
     f IN cbd_class_space k s0 xc U s chis (ev,chi,ac) /\
     fa IN cbd_arch_algebra k chis
     ==> cbd_arch_conv k fa f gx = ac fa * f gx`,
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `fa:((A->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let FIBB_SLAB_POINTS = prove
 (`!(k:A ring) alpha beta s0 gx.
     is_slab_fundamental_domain k alpha beta s0 /\ gx IN s0
     ==> gx IN group_carrier(general_linear_group(adele_ring k)) /\
         alpha <= idele_norm k (ring_matrix_det (adele_ring k) gx) /\
         idele_norm k (ring_matrix_det (adele_ring k) gx) <= beta`,
  REWRITE_TAC[is_slab_fundamental_domain; SUBSET; det_norm_slab;
              IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of a right translation for the weighted pairing of two        *)
(* members (the tree's theorem for functions with a central character).      *)
(* ------------------------------------------------------------------------- *)

let FIBB_PAIR_TRANSLATE = prove
 (`!(k:A ring) alpha beta s0 xc U1 s1 chis1 tb1 U2 s2 chis2 tb2 u v y.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\
     u IN cbd_class_space k s0 xc U1 s1 chis1 tb1 /\
     v IN cbd_class_space k s0 xc U2 s2 chis2 tb2 /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> (\x. u(ring_matrix_mul (adele_ring k) x y)) IN
         measure_lp
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) (&2) /\
         (\x. v(ring_matrix_mul (adele_ring k) x
                 (group_inv (general_linear_group(adele_ring k)) y))) IN
         measure_lp
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) (&2) /\
         measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\x. u(ring_matrix_mul (adele_ring k) x y) * cnj(v x) *
                Cx(idele_norm k (ring_matrix_det (adele_ring k) x)
                   rpow (-- &1))) =
         Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow &1) *
         measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\x. u x *
                cnj(v(ring_matrix_mul (adele_ring k) x
                       (group_inv (general_linear_group(adele_ring k)) y))) *
                Cx(idele_norm k (ring_matrix_det (adele_ring k) x)
                   rpow (-- &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIBB_MEMBER_FACTS)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [is_slab_fundamental_domain; hecke_character]) THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; `&1:real`;
      fv "u"; fv "v"; fv "y"]
     RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION)) THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The weight of the pairing: a power of the idele norm of the determinant   *)
(* is continuous on GL2 of the adeles (as in the proof of the tree's theorem *)
(* RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION), so it is  *)
(* measurable for the Haar measure; a slab fundamental domain is measurable. *)
(* ------------------------------------------------------------------------- *)

let FIBB_SLAB_MEASURABLE = prove
 (`!(k:A ring) alpha beta s0.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0
     ==> haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k))
           (@m:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               measure_space.
              haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) /\
         s0 IN measure_sets
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                     (adele_topology k)) m) /\
         measure_carrier
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) = s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `hm = @m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            measure_space.
           haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k))
             m` THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring (k:A ring)))
      (general_linear_topology (adele_ring k) (adele_topology k))
      (hm:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`]
    DET_NORM_SLAB_HAAR_MEASURABLE) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a ->
    ASSUME_TAC(MATCH_MP th (CONJ (ASSUME `number_field (k:A ring)`) a)))) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [fundamental_domain]) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RESTRICT_MEASURE]);;
(* ------------------------------------------------------------------------- *)
(* The integrand of the weighted pairing of two square integrable functions  *)
(* on a slab fundamental domain is integrable; the conjugate of an integral. *)
(* ------------------------------------------------------------------------- *)

let FIBB_MEASURE_INTEGRAL_CNJ = prove
 (`!(m:W measure_space) (f:W->complex).
     measure_integrable m f
     ==> measure_integrable m (\x. cnj(f x)) /\
         measure_integral m (\x. cnj(f x)) = cnj(measure_integral m f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:W measure_space`; `\x:W. Im((f:W->complex) x)`]
    MEASURE_REAL_INTEGRAL_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2; FORALL_2;
              GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_DEF; IM_DEF] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* A class space with the weighted pairing is an inner product space (the    *)
(* form is linear in the second argument: ip x y is the integral of          *)
(* y * cnj x * weight).                                                      *)
(* ------------------------------------------------------------------------- *)

let FIBB_CLASS_PAIR_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 xc U1 s1 chis1 tb1 U2 s2 chis2 tb2 u v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     u IN cbd_class_space k s0 xc U1 s1 chis1 tb1 /\
     v IN cbd_class_space k s0 xc U2 s2 chis2 tb2
     ==> measure_integrable
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. u gx * cnj(v gx) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIBB_MEMBER_FACTS)) THEN
  MATCH_MP_TAC RSO_PAIRING_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[]);;

let FIBB_CLASS_IPS_SPACE =
  let PAIR_INT_TAC a b =
    W(fun gl -> let fv = fibb_fv gl in
      MP_TAC(SPECL
       [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
        `cbd_ktypes (k:A ring)`; fv "tb"; fv "U"; fv "s";
        `cbd_ktypes (k:A ring)`; fv "tb"; fv a; fv b]
       FIBB_CLASS_PAIR_INTEGRABLE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC
  and POSITIVE_TAC =
    W(fun gl -> let fv = fibb_fv gl in
      MP_TAC(SPECL
       [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; `&1:real`;
        fv "U"; fv "s"; fv "tb"; fv "x"] STF_CLASS_POSITIVE)) THEN
    ASM_REWRITE_TAC[] in
  prove
   (`!(k:A ring) alpha beta s0 xc U s tb.
       number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
       hecke_character k xc /\ cbd_level k s U
       ==> ips_space (cbd_class_space k s0 xc U s (cbd_ktypes k) tb)
             (\x y. measure_integral
                      (restrict_measure
                        (@m. haar_measure
                               (general_linear_group(adele_ring k))
                               (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) s0)
                      (\gx. y gx * cnj(x gx) *
                            Cx(idele_norm k
                                 (ring_matrix_det (adele_ring k) gx)
                               rpow (-- &1))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ips_space] THEN
    W(fun gl -> let fv = fibb_fv gl in
      MP_TAC(SPECL [fv "k"; fv "s0"; fv "xc"; fv "s"; fv "U"; fv "tb"]
        GPS_CLASS_SUBSPACE)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN PAIR_INT_TAC "y" "x" THEN
      FIRST_X_ASSUM(MP_TAC o BETA_RULE o
        MATCH_MP FIBB_MEASURE_INTEGRAL_CNJ) THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
      GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN STRIP_TAC THEN PAIR_INT_TAC "y" "x" THEN
      PAIR_INT_TAC "z" "x" THEN
      W(fun (asl,w) ->
        let rhs = rand w in
        let fy = rand(lhand rhs) and fz = rand(rand rhs)
        and mu = rand(rator(lhand rhs)) in
        MP_TAC(BETA_RULE(ISPECL [mu; fy; fz] MEASURE_INTEGRAL_ADD))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      GEN_TAC THEN DISCH_TAC THEN POSITIVE_TAC THEN
      DISCH_THEN(fun th -> ACCEPT_TAC
       (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))));
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      POSITIVE_TAC THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);;
(* ------------------------------------------------------------------------- *)
(* From a finite basis of the module generated by a space of functions (the  *)
(* form of GPS_FINDIM) to ips_finite_dimensional.                            *)
(* ------------------------------------------------------------------------- *)

let FIBB_IPS_SPAN_INSERT = prove
 (`!(v:(W->complex)->bool) a b f.
     f IN ips_span v ==> (\x. a * b x + f x) IN ips_span (b INSERT v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `u:num->W->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC p`; `\i. if i = SUC p then (a:complex) else c i`;
    `\i. if i = SUC p then (b:W->complex) else u i`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; IN_INSERT] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:W` THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= p ==> ~(i = SUC p)`]]);;

let FIBB_MODULE_SPAN_IPS_SPAN = prove
 (`!(G:(W->complex)group) e t.
     module complex_ring (G,e) /\
     group_id G = (\x. Cx(&0)) /\
     group_mul G = (\f1 f2 x. f1 x + f2 x) /\
     e = (\a f x. a * f x) /\
     FINITE t /\ t SUBSET group_carrier G
     ==> module_span complex_ring (G,e) t SUBSET ips_span t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`t:(W->complex)->bool`,`t:(W->complex)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[MATCH_MP MODULE_SPAN_EMPTY
     (ASSUME `module complex_ring (G:(W->complex)group,e)`)] THEN
    ASM_REWRITE_TAC[SUBSET; IN_SING; FORALL_UNWIND_THM2; ips_span;
                    IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `\i:num. Cx(&0)`; `\(i:num) (x:W). Cx(&0)`] THEN
    REWRITE_TAC[IN_NUMSEG; ARITH_RULE `~(1 <= i /\ i <= 0)`] THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:W->complex`; `t:(W->complex)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[MATCH_MP MODULE_SPAN_INSERT
   (CONJ (ASSUME `module complex_ring (G:(W->complex)group,e)`)
         (ASSUME `(b:W->complex) IN group_carrier G`))] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `f:W->complex`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIBB_IPS_SPAN_INSERT THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let FIBB_IPS_FINDIM_OF_MODULE_BASIS = prove
 (`!(s:(W->complex)->bool) ip bs.
     ips_space s ip /\ FINITE bs /\
     module_basis complex_ring
       (submodule_generated complex_ring
          (product_module (:W) (\i. ring_module complex_ring)) s) bs
     ==> ips_finite_dimensional s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module complex_ring
      (product_module (:W) (\i:W. ring_module complex_ring))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product_module (:W) (\i:W. ring_module complex_ring) =
    (product_group (:W) (\i:W. ring_additive_group complex_ring),
     (\(a:complex) (f:W->complex) (x:W). a * f x))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[product_module; ring_module; FST; SND; RESTRICTION_UNIV;
                COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC
   `G0 = product_group (:W) (\i:W. ring_additive_group complex_ring)` THEN
  ABBREV_TAC `e0 = \(a:complex) (f:W->complex) (x:W). a * f x` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier G0 = (:W->complex) /\
    group_id G0 = (\x:W. Cx(&0)) /\
    group_inv G0 = (\f (x:W). --(f x)) /\
    group_mul G0 = (\f1 f2 (x:W). f1 x + f2 x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G0" THEN
    REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                RESTRICTION_UNIV; CARTESIAN_PRODUCT_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule complex_ring (G0:(W->complex)group,e0) s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_space]) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET_UNIV;
                    COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    EXPAND_TAC "e0" THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:W->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x:W. --(f x)) = (\x. --Cx(&1) * (f:W->complex) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span complex_ring (G0:(W->complex)group,e0) s = s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `module complex_ring (subgroup_generated G0 (s:(W->complex)->bool),
                         (e0:complex->(W->complex)->(W->complex)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `(G0:(W->complex)group,
        (e0:complex->(W->complex)->(W->complex)))`;
      `s:(W->complex)->bool`] MODULE_SUBMODULE_GENERATED) THEN
    ASM_REWRITE_TAC[submodule_generated];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "module_basis")) THEN
  ASM_SIMP_TAC[submodule_generated; module_basis; module_independent;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`subgroup_generated G0 (s:(W->complex)->bool)`;
    `e0:complex->(W->complex)->(W->complex)`;
    `bs:(W->complex)->bool`] FIBB_MODULE_SPAN_IPS_SPAN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ips_finite_dimensional] THEN
  EXISTS_TAC `bs:(W->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IPS_SPAN_SUBSET THEN
  EXISTS_TAC `ip:(W->complex)->(W->complex)->complex` THEN
  ASM_REWRITE_TAC[]);;

let FIBB_CLASS_IPS_FINDIM = prove
 (`!(k:A ring) alpha beta s0 xc md U s ev chi ac fa.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(ac fa = Cx(&0))
     ==> ips_finite_dimensional
           (cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,ac))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "U";
      fv "s"; fv "ev"; fv "chi"; fv "ac"; fv "fa"] GPS_FINDIM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(FIBB_CHOOSE ["bs"] STRIP_ASSUME_TAC) THEN
  W(fun (asl,w) -> let fv = fibb_fv (asl,w) in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      rand(rand w)] FIBB_CLASS_IPS_SPACE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun ipth -> FIRST_ASSUM(fun mb -> FIRST_ASSUM(fun fin ->
    MATCH_ACCEPT_TAC(MATCH_MP FIBB_IPS_FINDIM_OF_MODULE_BASIS
      (CONJ ipth (CONJ fin mb)))))));;
(* ------------------------------------------------------------------------- *)
(* The finite elements that are integral units at the primes outside s form  *)
(* a group: the quotient g2^-1 g1 of two of them is one. (The local          *)
(* component at a prime is the matrix map of a ring homomorphism; the lemmas *)
(* on integral matrices are adapted from FLT/orbitalcover.ml.)               *)
(* ------------------------------------------------------------------------- *)

let FIBB_IN_INTEGRAL_MATRIX_SET_MAT2 = prove
 (`!(u:W->bool) a b c d.
     ring_mat2 a b c d IN integral_matrix_set u <=>
     a IN u /\ b IN u /\ c IN u /\ d IN u`,
  REWRITE_TAC[integral_matrix_set; IN_ELIM_THM;
              TAUT `p /\ q /\ r /\ s ==> t <=> p /\ q ==> r /\ s ==> t`;
              RIGHT_FORALL_IMP_THM; FORALL_2; RING_MAT2_COMPONENT;
              GSYM CONJ_ASSOC]);;

let FIBB_INTEGRAL_MATRIX_SET_MUL = prove
 (`!(r:W ring) u m1 m2.
     u SUBSET ring_carrier r /\
     (!x y. x IN u /\ y IN u
            ==> ring_add r x y IN u /\ ring_mul r x y IN u) /\
     m1 IN integral_matrix_set u /\ m2 IN integral_matrix_set u
     ==> ring_matrix_mul r m1 m2 IN integral_matrix_set u`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[FIBB_IN_INTEGRAL_MATRIX_SET_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:W. x IN u ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; FIBB_IN_INTEGRAL_MATRIX_SET_MAT2]);;

let FIBB_INTEGRAL_UNITS_SET_QUOTIENT = prove
 (`!(r:W ring) u g1 g2.
     u SUBSET ring_carrier r /\
     (!x y. x IN u /\ y IN u
            ==> ring_add r x y IN u /\ ring_mul r x y IN u) /\
     g1 IN integral_units_set r u /\ g2 IN integral_units_set r u
     ==> group_mul (general_linear_group r)
           (group_inv (general_linear_group r) g2) g1 IN
         integral_units_set r u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN CONJ_TAC THEN
  MATCH_MP_TAC FIBB_INTEGRAL_MATRIX_SET_MUL THEN ASM_REWRITE_TAC[]);;

let FIBB_SUBRING_GENERATED_CLOSED = prove
 (`!(r:W ring) t x y.
     x IN ring_carrier(subring_generated r t) /\
     y IN ring_carrier(subring_generated r t)
     ==> ring_add r x y IN ring_carrier(subring_generated r t) /\
         ring_mul r x y IN ring_carrier(subring_generated r t)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (r:W ring) t`; `x:W`; `y:W`]
      RING_ADD);
    MP_TAC(ISPECL [`subring_generated (r:W ring) t`; `x:W`; `y:W`]
      RING_MUL)] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

let FIBB_LOCAL_INTEGRAL_SET_QUOTIENT = prove
 (`!(k:A ring) P a b.
     a IN local_integral_set k P /\ b IN local_integral_set k P
     ==> group_mul
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (group_inv
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             b) a IN
         local_integral_set k P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_integral_set] THEN STRIP_TAC THEN
  MATCH_MP_TAC FIBB_INTEGRAL_UNITS_SET_QUOTIENT THEN
  ASM_REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC FIBB_SUBRING_GENERATED_CLOSED);;

let FIBB_LOCAL_AT_QUOTIENT = prove
 (`!(k:A ring) P g1 g2.
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     g1 IN group_carrier(general_linear_group(adele_ring k)) /\
     g2 IN group_carrier(general_linear_group(adele_ring k))
     ==> local_at k P
           (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) g2) g1) =
         group_mul
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (group_inv
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (local_at k P g2))
           (local_at k P g1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`] RSWA_LOCAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RSWA_LOCAL_AT_MAP_ALT; GENERAL_LINEAR_GROUP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MUL; RING_MATRIX_MAP_INV; RING_MATRIX_INV;
               IN_GENERAL_LINEAR_GROUP]);;
(* ------------------------------------------------------------------------- *)
(* The pairing of the translates by g1 and g2 is a nonzero multiple of the   *)
(* pairing of the translate of the first by g2^-1 g1 with the second.        *)
(* ------------------------------------------------------------------------- *)

let FIBB_GL_MUL_FACTS = prove
 (`!(r:W ring) (x:W^2^2) y z.
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r) /\
     z IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r) /\
         ring_matrix_mul r x (ring_matrix_mul r y z) =
         ring_matrix_mul r (ring_matrix_mul r x y) z /\
         group_inv (general_linear_group r) x IN
         group_carrier(general_linear_group r) /\
         group_inv (general_linear_group r)
           (group_inv (general_linear_group r) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_INV; GROUP_MUL_ASSOC]);;

let FIBB_INTEGRAL_EQ_ON_SLAB = prove
 (`!(k:A ring) alpha beta s0 f1 f2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     (!gx. gx IN s0 ==> f1 gx = f2 gx)
     ==> measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) f1:complex =
         measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) f2`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [rand(rator(lhand w)); rand(lhand w); rand(rand w)]
      MEASURE_INTEGRAL_EQ_ON)) THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL [fv "k"; fv "alpha"; fv "beta"; fv "s0"]
      FIBB_SLAB_MEASURABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

let FIBB_FING_QUOTIENT = prove
 (`!(k:A ring) s g1 g2.
     g1 IN finite_adelic_gl_subgroup k /\
     g2 IN finite_adelic_gl_subgroup k /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> local_at k P g1 IN local_integral_set k P /\
              local_at k P g2 IN local_integral_set k P)
     ==> g1 IN group_carrier(general_linear_group(adele_ring k)) /\
         g2 IN group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring k)) g2) g1 IN
         finite_adelic_gl_subgroup k /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN s)
              ==> local_at k P
                    (ring_matrix_mul (adele_ring k)
                       (group_inv (general_linear_group(adele_ring k)) g2)
                       g1) IN
                  local_integral_set k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP)) THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIBB_LOCAL_AT_QUOTIENT] THEN
    MATCH_MP_TAC FIBB_LOCAL_INTEGRAL_SET_QUOTIENT THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[]]);;

let FIBB_PAIR_TRANSLATES_REDUCE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis1 tb1 chis2 tb2 x1 x2 g1 g2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\ cbd_level k s U /\
     x1 IN cbd_class_space k s0 xc U s chis1 tb1 /\
     x2 IN cbd_class_space k s0 xc U s chis2 tb2 /\
     g1 IN finite_adelic_gl_subgroup k /\
     g1 IN group_carrier(general_linear_group(adele_ring k)) /\
     g2 IN group_carrier(general_linear_group(adele_ring k)) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> local_at k P g1 IN local_integral_set k P) /\
     measure_integral
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0)
       (\gx. x1(ring_matrix_mul (adele_ring k) gx
                 (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) g2)
                    g1)) *
             cnj(x2 gx) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                rpow (-- &1))) = Cx(&0)
     ==> measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. x1(ring_matrix_mul (adele_ring k) gx g1) *
                 cnj(x2(ring_matrix_mul (adele_ring k) gx g2)) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      fv "chis1"; fv "tb1"; fv "x1"; fv "g1"] RS_TRANSLATE)) THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(FIBB_CHOOSE ["U'"]
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let u1 = rand(rator(concl(snd(hd asl)))) in
    let g2 = fv "g2" in
    let ginv = tryfind (fun (_,th) -> find_term (fun t ->
       match t with
         Comb(Comb(Const("group_inv",_),_),v) -> v = g2
       | _ -> false) (concl th)) asl in
    SUBGOAL_THEN (mk_comb(mk_comb(rator(rator(concl(snd(el 6 asl)))),ginv),
                          rand(concl(snd(el 6 asl)))))
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIBB_GL_MUL_FACTS]; ALL_TAC] THEN
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U'"; fv "s";
      fv "chis1"; fv "tb1"; fv "U"; fv "s"; fv "chis2"; fv "tb2"; u1;
      fv "x2"; ginv] FIBB_PAIR_TRANSLATE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  W(fun (asl,w) ->
    let ante,cons = dest_imp w in
    let ia,rhs = dest_eq ante in
    let ib = rand rhs and ig = lhand cons in
    let ih0 = tryfind (fun (_,th) ->
       let l,r = dest_eq(concl th) in
       if r = `Cx(&0)` && fst(dest_const(fst(strip_comb l))) =
                          "measure_integral"
       then l else fail()) asl in
    SUBGOAL_THEN (mk_conj(mk_eq(ia,ih0),mk_eq(ib,ig)))
     (fun th -> REWRITE_TAC[th])) THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIBB_INTEGRAL_EQ_ON_SLAB THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    W(fun gl -> let fv = fibb_fv gl in
      MP_TAC(SPECL [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "gx"]
        FIBB_SLAB_POINTS)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[FIBB_GL_MUL_FACTS];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT2
     (REWRITE_RULE[IN_GENERAL_LINEAR_GROUP] th)))]);;
(* ------------------------------------------------------------------------- *)
(* The pairing of the translate of a member by an element u h u' of the      *)
(* double coset U h U with a second member of the same level is a positive   *)
(* multiple of the pairing of the translate by h.                            *)
(* ------------------------------------------------------------------------- *)

let FIBB_INTEGRABLE_EQ_ON_SLAB = prove
 (`!(k:A ring) alpha beta s0 f1 f2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     (!gx. gx IN s0 ==> f1 gx = f2 gx) /\
     measure_integrable
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k)
                   (adele_topology k)) m) s0) (f2:
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     ==> measure_integrable
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0) f1`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [rand(rator w); rand w; fibb_fv (asl,w) "f2"]
      MEASURE_INTEGRAL_EQ_ON)) THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL [fv "k"; fv "alpha"; fv "beta"; fv "s0"]
      FIBB_SLAB_MEASURABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

let FIBB_SLAB_POINT_TAC : tactic =
  GEN_TAC THEN DISCH_TAC THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "gx"]
      FIBB_SLAB_POINTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[FIBB_GL_MUL_FACTS];;

let FIBB_COSET_PAIR = prove
 (`!(k:A ring) alpha beta s0 xc U s chis1 tb1 chis2 tb2 x1 x2 h u u'.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\ cbd_level k s U /\
     x1 IN cbd_class_space k s0 xc U s chis1 tb1 /\
     x2 IN cbd_class_space k s0 xc U s chis2 tb2 /\
     h IN finite_adelic_gl_subgroup k /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> local_at k P h IN local_integral_set k P) /\
     u IN U /\ u' IN U
     ==> measure_integrable
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. x1(ring_matrix_mul (adele_ring k) gx
                     (ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k) u h) u')) *
                 cnj(x2 gx) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1))) /\
         measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. x1(ring_matrix_mul (adele_ring k) gx
                     (ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k) u h) u')) *
                 cnj(x2 gx) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1))) =
         Cx(idele_norm k (ring_matrix_det (adele_ring k) u) rpow &1) *
         measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. x1(ring_matrix_mul (adele_ring k) gx h) * cnj(x2 gx) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET] (MATCH_MP SUBGROUP_OF_IMP_SUBSET
   (INST_TYPE [`:2`,`:N`] (ISPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP)))) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let x,bod = dest_forall(concl(snd(hd asl))) in
    MAP_EVERY (fun n ->
      SUBGOAL_THEN (vsubst [fv n,x] (rand bod)) ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC]) ["u"; "u'"; "h"]) THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(ISPECL [rand(concl(snd(find (fun (_,th) ->
              is_binary "subgroup_of" (concl th)) (fst gl))));
                   fv "U"; fv "u"] IN_SUBGROUP_INV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      fv "chis1"; fv "tb1"; fv "x1"; fv "h"] RS_TRANSLATE)) THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(FIBB_CHOOSE ["U'"]
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let mem v = snd(find (fun (_,th) ->
       is_binary "IN" (concl th) && lhand(concl th) = v &&
       fst(dest_const(fst(strip_comb(rand(concl th))))) =
       "cbd_class_space") asl) in
    STRIP_ASSUME_TAC(MATCH_MP FIBB_MEMBER_FACTS (mem(fv "x1"))) THEN
    STRIP_ASSUME_TAC(MATCH_MP FIBB_MEMBER_FACTS (mem(fv "x2"))) THEN
    MP_TAC(BETA_RULE(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U'"; fv "s";
      fv "chis1"; fv "tb1"; fv "U"; fv "s"; fv "chis2"; fv "tb2";
      rand(rator(concl(snd(hd asl)))); fv "x2"; fv "u"]
     FIBB_PAIR_TRANSLATE))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  W(fun (asl,w) -> let fv = fibb_fv (asl,w) in
    MP_TAC(BETA_RULE(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0";
      rand(rator(concl(snd(hd asl)))); fv "x2"] RSO_PAIRING_INTEGRABLE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FIBB_INTEGRABLE_EQ_ON_SLAB THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    W(fun (asl,w) -> EXISTS_TAC(rand(concl(snd(find (fun (_,th) ->
        fst(dest_const(fst(strip_comb(concl th)))) = "measure_integrable")
        asl))))) THEN
    ASM_REWRITE_TAC[] THEN FIBB_SLAB_POINT_TAC;
    W(fun (asl,w) ->
      let eq = concl(snd(find (fun (_,th) ->
        is_eq(concl th) &&
        fst(dest_const(fst(strip_comb(lhand(concl th))))) =
        "measure_integral") asl)) in
      let l,r = dest_eq w in
      SUBGOAL_THEN (mk_conj(mk_eq(l,lhand eq),mk_eq(rand r,rand(rand eq))))
       (fun th -> REWRITE_TAC[th])) THENL
     [CONJ_TAC THEN MATCH_MP_TAC FIBB_INTEGRAL_EQ_ON_SLAB THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN FIBB_SLAB_POINT_TAC;
      ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* The double coset argument: V a subspace of a class space that is stable   *)
(* under the test functions of the level, x1 in V, x2 a member orthogonal to *)
(* V, h a finite element that is integral outside s. The test function of    *)
(* the double coset U h U (STF_LEVEL_DOUBLE_COSET) maps x1 to a nonzero      *)
(* multiple of the sum of its translates by representatives u h u'; each     *)
(* pairs with x2 like the translate by h, up to a positive factor.           *)
(* ------------------------------------------------------------------------- *)

let FIBB_ORTH_TRANSLATE_ZERO = prove
 (`!(k:A ring) alpha beta s0 xc U s ev chi ac sv fa x1 x2 h.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(ac fa = Cx(&0)) /\
     sv SUBSET cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,ac) /\
     (!f v. cbd_test_fn k (cbd_ktypes k) U s f /\ v IN sv
            ==> conv_op k f v IN sv) /\
     x1 IN sv /\
     x2 IN cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,ac) /\
     (!y. y IN sv
          ==> measure_integral
                (restrict_measure
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                            (adele_topology k)) m) s0)
                (\gx. y gx * cnj(x2 gx) *
                      Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                         rpow (-- &1))) = Cx(&0)) /\
     h IN finite_adelic_gl_subgroup k /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> local_at k P h IN local_integral_set k P)
     ==> measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m) s0)
           (\gx. x1(ring_matrix_mul (adele_ring k) gx h) * cnj(x2 gx) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
                    rpow (-- &1))) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14] ->
        MAP_EVERY ASSUME_TAC [c1;c2;c3;c4;c5;c6;c7;c11;c13;c14] THEN
        LABEL_TAC "stab" c9 THEN LABEL_TAC "orth" c12 THEN
        ASSUME_TAC c10 THEN
        ASSUME_TAC(MATCH_MP (REWRITE_RULE[SUBSET] c8) c10)
    | _ -> failwith "FIBB_ORTH_TRANSLATE_ZERO: conjuncts") THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL [fv "k"; fv "s"; fv "U"; fv "h"; fv "fa"]
      STF_LEVEL_DOUBLE_COSET)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(FIBB_CHOOSE ["f"; "c"; "m"; "gj"]
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (MP_TAC o MATCH_MP FIBB_SKOLEM_LT_2) (LABEL_TAC "dc")))))) THEN
  DISCH_THEN(FIBB_CHOOSE ["uj"; "vj"] (LABEL_TAC "gj")) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let j = `j:num` in
    let memx1 = snd(find (fun (_,th) ->
       is_binary "IN" (concl th) && lhand(concl th) = fv "x1" &&
       fst(dest_const(fst(strip_comb(rand(concl th))))) =
       "cbd_class_space") asl) in
    let tb = rand(rand(concl memx1)) in
    let inst = SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      `cbd_ktypes (k:A ring)`; tb; `cbd_ktypes (k:A ring)`; tb;
      fv "x1"; fv "x2"; fv "h"; mk_comb(fv "uj",j); mk_comb(fv "vj",j)]
     FIBB_COSET_PAIR in
    SUBGOAL_THEN
     (mk_forall(j,mk_imp(mk_comb(mk_comb(`(<):num->num->bool`,j),fv "m"),
                         snd(dest_imp(concl inst)))))
     (LABEL_TAC "cos") THENL
     [X_GEN_TAC j THEN DISCH_TAC THEN MATCH_MP_TAC inst THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "gj" (MP_TAC o SPEC j) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    STRIP_ASSUME_TAC(MATCH_MP FIBB_MEMBER_FACTS memx1) THEN
    LABEL_TAC "arch" (MATCH_MP FIBB_MEMBER_ARCH_CONV
     (CONJ memx1 (snd(find (fun (_,th) ->
        is_binary "IN" (concl th) && lhand(concl th) = fv "fa") asl)))) THEN
    USE_THEN "stab" (MP_TAC o SPECL [fv "f"; fv "x1"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "orth" (fun oth ->
      LABEL_TAC "zero" (MATCH_MP oth th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_level]) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let j = `j:num` in
    let zero = concl(snd(find (fun (_,th) ->
       is_eq(concl th) && rand(concl th) = `Cx(&0)` &&
       can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "conv_op"))
           (concl th)) asl)) in
    let mu = rand(rator(lhand zero)) and fconv = rand(lhand zero) in
    let gx,cbody = dest_abs fconv in
    let mul = rator(rator cbody) in
    let cos = snd(find (fun (s,_) -> s = "cos") asl) in
    let cj = snd(dest_imp(concl(SPEC j cos))) in
    let fj = rand(lhand cj) in
    let bj = snd(dest_abs fj) in
    let cc = mk_comb(mk_comb(mul,fv "c"),mk_comb(fv "ac",fv "fa")) in
    let ss = `{j:num | j < m}` in
    let fsum = mk_abs(gx,mk_comb(mk_comb(
       `vsum:(num->bool)->(num->complex)->complex`,ss),
       mk_abs(j,mk_comb(mk_comb(mul,cc),bj)))) in
    SUBGOAL_THEN
     (mk_eq(mk_comb(mk_comb(rator(rator(lhand zero)),mu),fsum),
            `Cx(&0)`))
     MP_TAC THENL
     [REMOVE_THEN "zero" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FIBB_INTEGRAL_EQ_ON_SLAB THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPECL [fv "k"; fv "alpha"; fv "beta"; fv "s0"; gx]
        FIBB_SLAB_POINTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "dc" (MP_TAC o SPECL [fv "x1"; gx]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "arch" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
               FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC j THEN DISCH_TAC THEN
      USE_THEN "gj" (MP_TAC o SPEC j) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let j = `j:num` in
    let ante = lhand w in
    let mu = rand(rator(lhand ante)) and fsum = rand(lhand ante) in
    let gx,vs = dest_abs fsum in
    let ss = rand(rator vs) and jb = rand vs in
    let jv,body = dest_abs jb in
    let cc = lhand body in
    MP_TAC(BETA_RULE(ISPECL [mu; mk_abs(jv,mk_abs(gx,body)); ss]
      MEASURE_INTEGRAL_VSUM)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC j THEN
      DISCH_TAC THEN USE_THEN "cos" (MP_TAC o SPEC j) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o SPEC cc o
        MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)]) THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "cos" (fun th -> SIMP_TAC[th; IN_ELIM_THM]) THEN
  W(fun (asl,w) ->
    let i = `i:num` in
    let vs = lhand(lhand w) in
    let ss = rand(rator vs) in
    let iv,body = dest_abs(rand vs) in
    let cos = snd(find (fun (s,_) -> s = "cos") asl) in
    let ci = snd(dest_imp(concl(SPEC iv cos))) in
    let rhs = rand(rand ci) in
    let rr = rand(lhand rhs) in
    let lt = lhand(concl(SPEC iv cos)) in
    SUBGOAL_THEN
     (mk_forall(iv,mk_imp(lt,mk_comb(mk_comb(`(<):real->real->bool`,
                                              `&0:real`),rr))))
     (LABEL_TAC "pos") THENL
     [X_GEN_TAC iv THEN DISCH_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gj" (MP_TAC o SPEC iv) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(fun sub ->
        MP_TAC(MATCH_MP sub th))) THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(vs,mk_comb(rator vs,
        mk_abs(iv,mk_comb(rator body,rhs)))))
     SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC iv THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "cos" (MP_TAC o SPEC iv) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC]) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT;
           VSUM_CX] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; GSYM DISJ_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SUM_POS_LT THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    USE_THEN "pos" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pos" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* FIB_CLASS_SIMPLE_OF_ORTH: a class space (trivial K-type, spherical table) *)
(* that is not simple has a stable subspace V that is neither {0} nor        *)
(* everything; x1 a nonzero member of V, x2 a nonzero member orthogonal to V *)
(* (the class space is an inner product space of finite dimension). For g1,  *)
(* g2 integral outside s the pairing of the translates is a multiple of the  *)
(* pairing of the translate of x1 by g2^-1 g1 with x2, which is 0 by the     *)
(* double coset argument.                                                    *)
(* ------------------------------------------------------------------------- *)

let FIB_CLASS_SIMPLE_OF_ORTH = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b ac.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\ cbd_level k s U /\
     cbd_table_spherical k (cbd_ktypes k)
       ((N,a,b),cbd_weight_type k (&0),ac) /\
     ~(cbd_class_simple k (cbd_ktypes k) U s
         (cbd_class_space k s0 xc U s (cbd_ktypes k)
            ((N,a,b),cbd_weight_type k (&0),ac)))
     ==> ?x1 x2.
            x1 IN cbd_class_space k s0 xc U s (cbd_ktypes k)
                    ((N,a,b),cbd_weight_type k (&0),ac) /\
            x2 IN cbd_class_space k s0 xc U s (cbd_ktypes k)
                    ((N,a,b),cbd_weight_type k (&0),ac) /\
            ~(x1 = (\gx. Cx(&0))) /\ ~(x2 = (\gx. Cx(&0))) /\
            (!(g1:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
              (g2:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                g1 IN finite_adelic_gl_subgroup k /\
                g2 IN finite_adelic_gl_subgroup k /\
                (!P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN s)
                     ==> local_at k P g1 IN local_integral_set k P /\
                         local_at k P g2 IN local_integral_set k P)
                ==> measure_integral
                      (restrict_measure
                        (@m. haar_measure
                               (general_linear_group(adele_ring k))
                               (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) s0)
                      (\gx. x1(ring_matrix_mul (adele_ring k) gx g1) *
                            cnj(x2(ring_matrix_mul (adele_ring k) gx g2)) *
                            Cx(idele_norm k
                                 (ring_matrix_det (adele_ring k) gx)
                               rpow (-- &1))) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [c1;c2;c3;c4;c5;c6;c7;c8] ->
        MAP_EVERY ASSUME_TAC [c1;c2;c3;c4;c5;c6] THEN
        FIBB_CHOOSE ["fa"]
         (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC)
         (REWRITE_RULE[cbd_table_spherical; cbd_arch_accepted; IN_ELIM_THM]
            c7) THEN
        FIBB_CHOOSE ["sv"]
         (CONJUNCTS_THEN2
           (fun vth -> match CONJUNCTS vth with
              [v1;v2;v3;v4;v5] ->
                MAP_EVERY ASSUME_TAC [v1;v2] THEN LABEL_TAC "add" v3 THEN
                LABEL_TAC "smul" v4 THEN LABEL_TAC "stab" v5
            | _ -> failwith "FIB_CLASS_SIMPLE_OF_ORTH: subspace")
           (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))
         (REWRITE_RULE[cbd_class_simple; NOT_FORALL_THM; NOT_IMP;
                       DE_MORGAN_THM] c8)
    | _ -> failwith "FIB_CLASS_SIMPLE_OF_ORTH: conjuncts") THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(FIBB_CHOOSE ["x1"] STRIP_ASSUME_TAC) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let sub = concl(snd(find (fun (_,th) ->
       is_binary "SUBSET" (concl th)) asl)) in
    let ww = rand sub in
    let tb = rand ww in
    let ev,rest = dest_pair tb in
    let chi = fst(dest_pair rest) in
    let ipsp = SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s"; tb]
     FIBB_CLASS_IPS_SPACE in
    let ip = rand(snd(dest_imp(concl ipsp))) in
    ASSUME_TAC(REWRITE_RULE[SUBSET] (ASSUME sub)) THEN
    MP_TAC ipsp THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; `&1:real`; fv "U";
      fv "s"; ev; chi; fv "ac"; fv "fa"] FIBB_CLASS_IPS_FINDIM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [ww; ip; fv "sv"]
      IPS_FINITE_DIMENSIONAL_PROPER_SUBSPACE_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(FIBB_CHOOSE ["x2"] (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[ips_orthogonal; IN_ELIM_THM]) ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth0"))) THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let x2 = fv "x2" in
    let orth0 = concl(snd(find (fun (s,_) -> s = "orth0") asl)) in
    let yv,bod = dest_forall orth0 in
    let ante,eq = dest_imp bod in
    let lam = rand(lhand eq) in
    let lam' = vsubst [yv,x2; x2,yv] lam in
    let orth = mk_forall(yv,mk_imp(ante,
       mk_eq(mk_comb(rator(lhand eq),lam'),rand eq))) in
    let ipth = snd(find (fun (_,th) ->
       try fst(dest_const(fst(strip_comb(concl th)))) = "ips_space"
       with Failure _ -> false) asl) in
    let sym = el 3 (CONJUNCTS(REWRITE_RULE[ips_space] ipth)) in
    SUBGOAL_THEN orth (LABEL_TAC "orth") THENL
     [X_GEN_TAC yv THEN DISCH_TAC THEN
      MP_TAC(SPECL [yv; x2] sym) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "orth0" (fun th -> ASM_SIMP_TAC[th; CNJ_CX]);
      ALL_TAC]) THEN
  W(fun gl -> let fv = fibb_fv gl in
    MAP_EVERY EXISTS_TAC [fv "x1"; fv "x2"]) THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = fibb_fv gl in
    MP_TAC(SPECL [fv "k"; fv "s"; fv "g1"; fv "g2"] FIBB_FING_QUOTIENT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  W(fun (asl,w) ->
    let fv = fibb_fv (asl,w) in
    let sub = concl(snd(find (fun (_,th) ->
       is_binary "SUBSET" (concl th)) asl)) in
    let tb = rand(rand sub) in
    let ev,rest = dest_pair tb in
    let chi = fst(dest_pair rest) in
    let hh = lhand(concl(snd(find (fun (_,th) ->
       is_binary "IN" (concl th) &&
       (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
            "ring_matrix_mul" with Failure _ -> false) &&
       (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
            "finite_adelic_gl_subgroup" with Failure _ -> false)) asl))) in
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      ev; chi; fv "ac"; fv "sv"; fv "fa"; fv "x1"; fv "x2"; hh]
     FIBB_ORTH_TRANSLATE_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "U"; fv "s";
      `cbd_ktypes (k:A ring)`; tb; `cbd_ktypes (k:A ring)`; tb;
      fv "x1"; fv "x2"; fv "g1"; fv "g2"] FIBB_PAIR_TRANSLATES_REDUCE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]));;
(* ========================================================================= *)
(* The crossing statements FIB_SIMPLE, FIB_SIMPLE_K6, FIB_SIMPLE_K and       *)
(* FIB_FIBRE, derived from the statements above and those of the other       *)
(* files. (The weight type 0 is a K-type: RSP_W0_IN_KTYPES of                *)
(* FLT/cbd_rs_factorization.ml.)                                             *)
(* ========================================================================= *)
let fibb_jfv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("fibb_jfv: no free variable "^name);;
let rec FIBB_JCHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (FIBB_JCHOOSE rest ttac)
   th;;
let FIBB_JASSUME (th:thm) : tactic = MAP_EVERY ASSUME_TAC (CONJUNCTS th);;
let FIBB_JASM_KEEP (names:string list) (p:term->bool) (ttac:thm_tactic) :
   tactic =
  FIRST_ASSUM(ttac o check (fun th ->
    let fv = map (fst o dest_var) (frees(concl th)) in
    forall (fun n -> mem n fv) names && p (concl th)));;
let fibb_jhead (c:string) (t:term) =
  try fst(dest_const(fst(strip_comb t))) = c with Failure _ -> false;;
(* forward step: th is |- !x1 .. xn. P ==> Q (after beta reduction of the
   instance); prove P from the assumptions by rewriting with the extra
   theorems ths, pass |- Q on *)
let FIBB_JSTEP (ths:thm list) (tms:(string->term)->term list) (th:thm)
    (ttac:thm_tactic) : tactic =
  fun gl ->
    let th' = BETA_RULE (ISPECL (tms (fibb_jfv gl)) th) in
    (SUBGOAL_THEN (lhand(concl th')) ASSUME_TAC THENL
      [ASM_REWRITE_TAC ths THEN NO_TAC;
       POP_ASSUM(fun pth -> ttac (MP th' pth))]) gl;;
(* a statement !L e. HYP ==> body, with HYP the assumption labelled "hyp" *)
let FIBB_JLT (th:thm) (ttac:thm_tactic) : tactic =
  USE_THEN "hyp" (fun h gl ->
    ttac (MP (SPECL [fibb_jfv gl "L"; fibb_jfv gl "e"] th) h) gl);;
(* the same after the seed has been named: the assumption "seed" is
   |- SEED = (NL,AL,BL) *)
let FIBB_JLTS (th:thm) (ttac:thm_tactic) : tactic =
  USE_THEN "hyp" (fun h -> USE_THEN "seed" (fun eq gl ->
    ttac (PURE_REWRITE_RULE[eq]
            (MP (SPECL [fibb_jfv gl "L"; fibb_jfv gl "e"] th) h)) gl));;
let FIBB_JWEIGHT_TYPE_NO_REAL = prove
 (`!(k:A ring) wt.
     real_infinite_places k = {}
     ==> cbd_weight_type k wt = cbd_weight_type k (&0)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_weight_type; NOT_IN_EMPTY]);;
let FIBB_JAGREES_TRANS = prove
 (`!(k:A ring) (p1:(A->bool)#((A->bool)->R)#((A->bool)->R)) p2 p3.
     agrees_away_from_finite k p1 p2 /\ agrees_away_from_finite k p2 p3
     ==> agrees_away_from_finite k p1 p3`,
  REWRITE_TAC[FORALL_PAIR_THM; agrees_away_from_finite] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u1:(A->bool)->bool` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `u2:(A->bool)->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(u1:(A->bool)->bool) UNION u2` THEN
  ASM_SIMP_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM]);;

let fibb_j_FIB_SIMPLE =
 `!(k:A ring) xi N a b chi ch.
     number_field k /\ real_infinite_places k = {} /\
     hecke_character k xi /\ has_modulus k xi (&1) /\
     cbd_cuspidal k xi (cbd_ktypes k) ((N,a,b),chi,ch) /\
     cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ch) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a P = al + be /\ b P = al * be) /\
     (!B. ?t. FINITE t /\
              (!P. P IN t
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              B < sum t (\P. norm(a P) pow 2 /
                             &(ideal_norm (ring_of_integers k) P)))
     ==> cbd_table_simple k xi (cbd_ktypes k) ((N,a,b),chi,ch)`;;
let fibb_j_FIB_SIMPLE_K6 =
 `!(L:A ring) (e:(A->A)->int^2^2).
   number_field L /\
   galois_extension(subfield_generated L {},L) I /\
   group_isomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) e /\
   lt_det_dictionary_row L e
   ==> (!xi ch.
     hecke_character ((subfield_generated L (fixed_field L (lt_quat_h L e))):A
   ring) xi /\ has_modulus (subfield_generated L (fixed_field L (lt_quat_h L
   e))) xi (&1) /\
     cbd_cuspidal (subfield_generated L (fixed_field L (lt_quat_h L e))) xi
   (cbd_ktypes (subfield_generated L (fixed_field L (lt_quat_h L e))))
       ((eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L
   e))),cbd_weight_type (subfield_generated L (fixed_field L (lt_quat_h L e)))
   (&0),ch) /\
     cbd_table_spherical (subfield_generated L (fixed_field L (lt_quat_h L
   e))) (cbd_ktypes (subfield_generated L (fixed_field L (lt_quat_h L e))))
       ((eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L
   e))),cbd_weight_type (subfield_generated L (fixed_field L (lt_quat_h L e)))
   (&0),ch)
     ==> cbd_table_simple (subfield_generated L (fixed_field L (lt_quat_h L
   e))) xi (cbd_ktypes (subfield_generated L (fixed_field L (lt_quat_h L e))))
           ((eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L
   e))),cbd_weight_type (subfield_generated L (fixed_field L (lt_quat_h L e)))
   (&0),ch))`;;
let fibb_j_FIB_SIMPLE_K =
 `!(L:A ring) (e:(A->A)->int^2^2).
   number_field L /\
   galois_extension(subfield_generated L {},L) I /\
   group_isomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) e /\
   lt_det_dictionary_row L e
   ==> (!xi N a b wt ch.
     hecke_character ((subfield_generated L (fixed_field L (lt_det_ker L
   e))):A ring) xi /\ has_modulus (subfield_generated L (fixed_field L
   (lt_det_ker L e))) xi (&1) /\
     cbd_cuspidal (subfield_generated L (fixed_field L (lt_det_ker L e))) xi
   (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
       ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch) /\
     agrees_away_from_finite ((subfield_generated L (fixed_field L (lt_quat_h
   L e))):A ring)
       (formal_base_change ((subfield_generated L (fixed_field L (lt_det_ker L
   e))),(subfield_generated L (fixed_field L (lt_quat_h L e)))) I complex_ring
   (N,a,b)) (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
   /\
     cbd_table_spherical (subfield_generated L (fixed_field L (lt_det_ker L
   e))) (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
       ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch)
     ==> cbd_table_simple (subfield_generated L (fixed_field L (lt_det_ker L
   e))) xi (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
           ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch))`;;
let fibb_j_FIB_FIBRE =
 `!(L:A ring) (e:(A->A)->int^2^2).
   number_field L /\
   galois_extension(subfield_generated L {},L) I /\
   group_isomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) e /\
   lt_det_dictionary_row L e
   ==> (!xi N a b wt ch s.
     hecke_character ((subfield_generated L (fixed_field L (lt_det_ker L
   e))):A ring) xi /\ has_modulus (subfield_generated L (fixed_field L
   (lt_det_ker L e))) xi (&1) /\
     cbd_xi_positive (subfield_generated L (fixed_field L (lt_det_ker L e)))
   xi /\
     cbd_cuspidal (subfield_generated L (fixed_field L (lt_det_ker L e))) xi
   (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
       ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch) /\
     agrees_away_from_finite ((subfield_generated L (fixed_field L (lt_quat_h
   L e))):A ring)
       (formal_base_change ((subfield_generated L (fixed_field L (lt_det_ker L
   e))),(subfield_generated L (fixed_field L (lt_quat_h L e)))) I complex_ring
   (N,a,b)) (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
   /\
     cbd_table_casimir (subfield_generated L (fixed_field L (lt_det_ker L e)))
   (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
       ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch) (Cx(&1 / &4)) /\
     cbd_table_spherical (subfield_generated L (fixed_field L (lt_det_ker L
   e))) (cbd_ktypes (subfield_generated L (fixed_field L (lt_det_ker L e))))
       ((N,a,b),cbd_weight_type (subfield_generated L (fixed_field L
   (lt_det_ker L e))) wt,ch) /\
     s IN group_carrier(galois_group ((subfield_generated L {}):A
   ring,(subfield_generated L (fixed_field L (lt_det_ker L e)))) I)
     ==> ?om t. finite_order_hecke_character (subfield_generated L
   (fixed_field L (lt_det_ker L e))) om /\
                (!z. ring_unit (adele_ring (subfield_generated L (fixed_field
   L (lt_quat_h L e)))) z
                     ==> om(idelic_norm ((subfield_generated L (fixed_field L
   (lt_det_ker L e))),(subfield_generated L (fixed_field L (lt_quat_h L e))))
   I z) = Cx(&1)) /\
                FINITE t /\
                !P. prime_ideal (ring_of_integers (subfield_generated L
   (fixed_field L (lt_det_ker L e)))) P /\
                    ~(P = {ring_0 (subfield_generated L (fixed_field L
   (lt_det_ker L e)))}) /\ ~(P IN t)
                    ==> a(IMAGE s P) = om(uniformizer_idele
   (subfield_generated L (fixed_field L (lt_det_ker L e))) P) * a P /\
                        b(IMAGE s P) =
                        om(uniformizer_idele (subfield_generated L
   (fixed_field L (lt_det_ker L e))) P) pow 2 * b P)`;;

let FIB_SIMPLE = prove
 (fibb_j_FIB_SIMPLE,
  REPEAT GEN_TAC THEN DISCH_THEN FIBB_JASSUME THEN
  REWRITE_TAC[cbd_table_simple] THEN
  MAP_EVERY X_GEN_TAC
   [`U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
   `s:(A->bool)->bool`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
  STRIP_TAC THEN
  FIBB_JSTEP []
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "U"; v "s";
               v "N"; v "a"; v "b"; v "chi"; v "ch"])
    FIB_CLASS_SPACE_KTYPE
    (DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [REWRITE_TAC[cbd_class_simple] THEN GEN_TAC THEN STRIP_TAC THEN
    DISJ1_TAC THEN ASM_SMT_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_table_spherical]) THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  FIBB_JSTEP [cbd_table_spherical]
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "U"; v "s";
               v "N"; v "a"; v "b"; v "ch"])
    FIB_CLASS_SIMPLE_OF_ORTH
    (FIBB_JCHOOSE ["x1"; "x2"] FIBB_JASSUME) THEN
  FIBB_JSTEP [cbd_table_spherical; UNION_IDEMPOT]
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "U"; v "s";
               v "U"; v "s"; v "N"; v "a"; v "b"; v "ch"; v "x1"; v "x2"])
    RS_ORTH ASSUME_TAC THEN
  W(fun gl -> let v = fibb_jfv gl in
    MP_TAC(SPECL [v "k"; v "a"; v "b"] FIB_SELF_PRODUCT_UNBOUNDED)) THEN
  ASM_REWRITE_TAC[]);;

let FIBB_JTOWER_K6 : tactic =
  FIBB_JLT G1_TOWER (fun th ->
    let cs = CONJUNCTS th in ASSUME_TAC(el 2 cs) THEN ASSUME_TAC(el 5 cs));;
let FIBB_JTOWER_K : tactic =
  FIBB_JLT G1_TOWER (fun th ->
    let cs = CONJUNCTS th in ASSUME_TAC(el 1 cs) THEN ASSUME_TAC(el 4 cs));;
let FIB_SIMPLE_K6 = prove
 (fibb_j_FIB_SIMPLE_K6,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIBB_JTOWER_K6 THEN
  FIBB_JLT G1_SEED_UNITARY (FIBB_JCHOOSE ["N"; "a"; "b"] (fun th ->
    SUBST_ALL_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))) THEN
  MATCH_MP_TAC FIB_SIMPLE THEN ASM_REWRITE_TAC[]);;
let FIB_SIMPLE_K = prove
 (fibb_j_FIB_SIMPLE_K,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIBB_JTOWER_K THEN
  FIBB_JLT G1_DIVERGENCE (fun th ->
    FIBB_JSTEP [] (fun v -> [v "N"; v "a"; v "b"]) th (fun th2 ->
      ASSUME_TAC(CONJUNCT1 th2) THEN ASSUME_TAC(CONJUNCT2 th2))) THEN
  MATCH_MP_TAC FIB_SIMPLE THEN ASM_REWRITE_TAC[]);;

let fibb_jpre =
  "\\(L:A ring) (e:(A->A)->int^2^2) " ^
  "(xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A-" ^
  ">bool)->bool)->complex) (N:A->bool) (a:(A->bool)->complex) " ^
  "(b:(A->bool)->complex) (wt:int) " ^
  "(ch:(((A->complex)->complex)^2^2->complex)->complex) (s:A->A) " ^
  "(sgi:A->A) " ^
  "(om0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A" ^
  "->bool)->bool)->complex) (j:num) " ^
  "(chj:(((A->complex)->complex)^2^2->complex)->complex) " ^
  "(NL:A->bool) (AL:(A->bool)->complex) (BL:(A->bool)->complex) " ^
  "(sg3:A->A).";;
let fibb_jt (body:string) =
  funpow 17 (snd o dest_abs) (parse_term(fibb_jpre ^ " " ^ body));;

let fibb_jkf = fibb_jt
    ("(subfield_generated L (fixed_field L (lt_det_ker L e)))");;
let fibb_jk6f = fibb_jt
    ("(subfield_generated L (fixed_field L (lt_quat_h L e)))");;
let fibb_jw0k = fibb_jt
    ("cbd_weight_type (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) (&0)");;
let fibb_jtwxi = fibb_jt
    ("\\z:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A-" ^
     ">bool)->bool). xi z * om0 z pow (2 * j)");;
let fibb_jtwa = fibb_jt
    ("\\P:A->bool. om0(uniformizer_idele (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))) P) pow j * a P");;
let fibb_jtwb = fibb_jt
    ("\\P:A->bool. om0(uniformizer_idele (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))) P) pow (2 * j) * b P");;
let fibb_jcjxi = fibb_jt
    ("\\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A-" ^
     ">bool)->bool). xi(adele_transport ((subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))),(subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e)))) s u)");;
let fibb_jcja = fibb_jt
    ("\\P:A->bool. a(IMAGE s P)");;
let fibb_jcjb = fibb_jt
    ("\\P:A->bool. b(IMAGE s P)");;
let fibb_jcjch = fibb_jt
    ("\\fa. ch(\\x:((A->complex)->complex)^2^2. if x IN " ^
     "group_carrier(general_linear_group(infinite_adele_ring " ^
     "(subfield_generated L (fixed_field L (lt_det_ker L e))))) " ^
     "then fa(ring_matrix_map (infinite_adele_transport " ^
     "((subfield_generated L (fixed_field L (lt_det_ker L " ^
     "e))),(subfield_generated L (fixed_field L (lt_det_ker L e)))) " ^
     "(inverse s)) x) else Cx(&0))");;

let FIB_FIBRE = prove
 (fibb_j_FIB_FIBRE,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cs THEN
    LABEL_TAC "pos" (el 2 cs) THEN LABEL_TAC "sph" (el 6 cs)) THEN
  (* the tower: K is a number field without real place, K6 over K is
     cyclic of degree 3 *)
  FIBB_JLT G1_TOWER (fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 1 cs) THEN ASSUME_TAC(el 4 cs) THEN
    FIBB_JCHOOSE ["sg3"; "hq"; "sgq"]
      (fun th2 -> let ds = CONJUNCTS th2 in
                  ASSUME_TAC(el 0 ds) THEN ASSUME_TAC(el 3 ds)) (el 7 cs)) THEN
  (* the K-type is the trivial one *)
  SUBGOAL_THEN (fibb_jt
    ("cbd_weight_type (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) wt = cbd_weight_type (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))) (&0)"))
  (fun th -> SUBST_ALL_TAC th THEN
             RULE_ASSUM_TAC(PURE_REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC FIBB_JWEIGHT_TYPE_NO_REAL THEN ASM_REWRITE_TAC[]; ALL_TAC]
   THEN
  (* the seed *)
  FIBB_JLT G1_SEED_UNITARY (FIBB_JCHOOSE ["NL"; "AL"; "BL"] (fun th ->
    SUBST_ALL_TAC(CONJUNCT1 th) THEN LABEL_TAC "seed" (CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))) THEN
  (* the automorphism and its inverse *)
  SUBGOAL_THEN
   (fibb_jt
    ("ring_automorphism (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) s /\\ ring_automorphism " ^
     "(subfield_generated L (fixed_field L (lt_det_ker L e))) " ^
     "(inverse s) /\\ (!x. x IN ring_carrier (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))) ==> inverse s (s x) = x)"))
   STRIP_ASSUME_TAC THENL
   [FIBB_JASM_KEEP ["s"] (fibb_jhead "IN") (fun th ->
      MP_TAC th THEN MP_TAC(MATCH_MP GALOIS_GROUP_INVERSE th)) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  (* the conjugate character and the conjugate table *)
  FIBB_JSTEP [] (fun v -> [fibb_jkf; v "s"; v "xi"]) FIB_CONJUGATE_CHARACTER
    (fun th -> let cs = CONJUNCTS th in
       ASSUME_TAC(el 0 cs) THEN
       MP_TAC(SPEC `&1` (el 1 cs)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
       MP_TAC(el 2 cs) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  FIBB_JSTEP [RSP_W0_IN_KTYPES]
    (fun v -> [fibb_jkf; v "s"; `inverse (s:A->A)`; v "xi"; v "N"; v "a";
               v "b"; `&0:int`; v "ch"])
    FIB_CONJUGATE_TABLE
    (fun th -> let cs = CONJUNCTS th in
       ASSUME_TAC(el 0 cs) THEN
       MP_TAC(el 1 cs) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
       MP_TAC(SPEC `Cx(&1 / &4)` (el 2 cs)) THEN ASM_REWRITE_TAC[] THEN
       DISCH_TAC) THEN
  (* the conjugate has base change the seed; unitary parameters *)
  FIBB_JLTS FIB_CONJUGATE_BASE_CHANGE (fun th ->
    FIBB_JSTEP [] (fun v -> [v "s"; v "N"; v "a"; v "b"]) th ASSUME_TAC) THEN
  FIBB_JLTS G1_DIVERGENCE (fun th ->
    FIBB_JSTEP [] (fun v -> [v "N"; v "a"; v "b"]) th
      (fun th2 -> ASSUME_TAC(CONJUNCT1 th2))) THEN
  FIBB_JLTS G1_DIVERGENCE (fun th ->
    FIBB_JSTEP [] (fun v -> [v "N"; fibb_jcja; fibb_jcjb]) th
      (fun th2 -> LABEL_TAC "uc" (CONJUNCT1 th2))) THEN
  (* the Artin character of K6 over K *)
  FIBB_JSTEP [] (fun v -> [fibb_jkf; fibb_jk6f; `I:A->A`; v "sg3"])
    FIB_ARTIN_CHARACTER
    (X_CHOOSE_THEN `om0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` (fun th ->
       let cs = CONJUNCTS th in
       ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
       MP_TAC(el 2 cs) THEN
       ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
       LABEL_TAC "omh" th)) THEN
  (* some twist of the table agrees with the conjugate *)
  SUBGOAL_THEN
   (fibb_jt
    ("?j. j < 3 /\\ agrees_away_from_finite (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))) (N,(\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow j * a P), (\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow (2 * j) * b P)) (N,(\\P. a(IMAGE s " ^
     "P)),(\\P. b(IMAGE s P)))"))
   MP_TAC THENL
   [REFUTE_THEN(LABEL_TAC "nag" o
      PURE_REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    W(fun gl -> let v = fibb_jfv gl in
      MP_TAC(BETA_RULE(ISPECL
       [fibb_jkf; fibb_jk6f; `I:A->A`; v "sg3"; v "om0"; v "N"; v "a"; v "b";
        v "N"; fibb_jcja; fibb_jcjb; v "NL"; v "AL"; v "BL"]
       FIB_TWISTS_UNBOUNDED))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "nag" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    (* the twist by the j-th power of the character *)
    FIBB_JSTEP []
      (fun v -> [fibb_jkf; v "xi"; v "N"; v "a"; v "b"; fibb_jw0k; v "ch";
                 v "om0"; v "j"])
      D12_TWIST
      (fun th -> let cs = CONJUNCTS th in
         ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
         FIBB_JCHOOSE ["chj"] (fun th2 -> let ds = CONJUNCTS th2 in
            ASSUME_TAC(el 0 ds) THEN
            MP_TAC(SPEC `Cx(&1 / &4)` (el 1 ds)) THEN ASM_REWRITE_TAC[] THEN
            DISCH_TAC THEN
            MP_TAC(el 2 ds) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) (el 2 cs))
   THEN
    SUBGOAL_THEN
     (fibb_jt
    ("cbd_table_spherical (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) (cbd_ktypes (subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e)))) ((N,(\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow j * a P), (\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow (2 * j) * b P)), cbd_weight_type " ^
     "(subfield_generated L (fixed_field L (lt_det_ker L e))) " ^
     "(&0),chj)"))
     ASSUME_TAC THENL
     [USE_THEN "sph" MP_TAC THEN REWRITE_TAC[cbd_table_spherical] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (fibb_jt
    ("cbd_xi_positive (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) (\\z. xi z * om0 z pow (2 * j))"))
     ASSUME_TAC THENL
     [USE_THEN "pos" MP_TAC THEN REWRITE_TAC[cbd_xi_positive] THEN
      MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
      DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
      ASM_SIMP_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    (* the twist has base change the seed, hence unitary parameters *)
    FIBB_JSTEP []
      (fun v -> [fibb_jkf; fibb_jk6f; `I:A->A`; v "sg3"; v "N"; v "a"; v "b";
                 v "om0"; v "j"])
      D12_TWIST_BC ASSUME_TAC THEN
    SUBGOAL_THEN
     (fibb_jt
    ("agrees_away_from_finite (subfield_generated L (fixed_field L " ^
     "(lt_quat_h L e))) (formal_base_change ((subfield_generated L " ^
     "(fixed_field L (lt_det_ker L e))),(subfield_generated L " ^
     "(fixed_field L (lt_quat_h L e)))) I complex_ring (N,(\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow j * a P), (\\P. " ^
     "om0(uniformizer_idele (subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))) P) pow (2 * j) * b P))) (NL,AL,BL)"))
     ASSUME_TAC THENL
     [MATCH_MP_TAC FIBB_JAGREES_TRANS THEN
      EXISTS_TAC (fibb_jt
    ("formal_base_change ((subfield_generated L (fixed_field L " ^
     "(lt_det_ker L e))),(subfield_generated L (fixed_field L " ^
     "(lt_quat_h L e)))) I complex_ring (N,a,b)")) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIBB_JLTS G1_DIVERGENCE (fun th ->
      FIBB_JSTEP [] (fun v -> [v "N"; fibb_jtwa; fibb_jtwb]) th
        (fun th2 -> LABEL_TAC "ut" (CONJUNCT1 th2))) THEN
    (* the inequality for the twist and the conjugate *)
    W(fun gl -> let v = fibb_jfv gl in
      MP_TAC(BETA_RULE(ISPECL
       [fibb_jkf; fibb_jtwxi; fibb_jcjxi; v "N"; fibb_jtwa; fibb_jtwb; v
   "chj"; v "N";
        fibb_jcja; fibb_jcjb; fibb_jcjch; `Cx(&1 / &4)`] RS_INEQUALITY))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ut" (X_CHOOSE_THEN `t1:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "uc" (X_CHOOSE_THEN `t2:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(t1:(A->bool)->bool) UNION t2` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the conclusion *)
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[agrees_away_from_finite] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`\z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
   (om0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z pow j`;
   `t:(A->bool)->bool`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_POW THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_POW_ONE];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[COMPLEX_POW_POW; MULT_AC]]);;


the_interface := cbd_fib_fibre_saved_interface;;
type_invention_error := cbd_fib_fibre_saved_tie;;
