(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE DICTIONARY BETWEEN RESIDUAL *)
(* MODULARITY AND EIGENVECTORS OF H^1 MODULO p. A system of integers c l (l  *)
(* a prime) is "residually modular of level M outside sp" (ml_res_modular p  *)
(* M sp c, FLT/ml_aut_modular_defs.ml) when a normalized eigenform of        *)
(* weight 2 on Gamma_0(M) has a_l congruent to c l, modulo a maximal ideal   *)
(* over p of the ring of algebraic integers, for the primes l outside sp not *)
(* dividing M. It "occurs in H^1(Gamma_0(M), k) outside sp" (ml_h1_eigen,    *)
(* FLT/ml_aut_defs.ml, at the system ml_theta_int k c) when a nonzero        *)
(* class is an eigenvector of these T_l with the values c l in the field k.  *)
(* The five main statements:                                                 *)
(*                                                                           *)
(*   ML_AUT_NE          the system a_l of an elliptic curve over Q whose mod *)
(*                      p representation is irreducible (p odd) is not       *)
(*                      Eisenstein (ml_non_eisenstein), over every field of  *)
(*                      characteristic p and outside every finite set        *)
(*   ML_RES_MODULAR_EC  ec_residually_modular_of_level w p M is              *)
(*                      ml_res_modular p M at the system ec_ap w and the set *)
(*                      of the bad primes of w and p                         *)
(*   ML_AUT_DICT_UP     residually modular ==> the system occurs in          *)
(*                      H^1(Gamma_0(M), k), k any field of characteristic p  *)
(*   ML_AUT_DICT_DOWN   a system that is not Eisenstein and occurs in        *)
(*                      H^1(Gamma_0(M), k) is residually modular             *)
(*   ML_AUT_DICT_EC     for such a curve: residually modular of level M <=>  *)
(*                      its system occurs in H^1(Gamma_0(M), F_p)            *)
(*                                                                           *)
(* The two directions are proved with annihilating polynomials and the       *)
(* Eichler-Shimura theorem, not with the period lattice.                     *)
(*                                                                           *)
(* HOW THE PROOFS GO.                                                        *)
(*  (1) ML_AUT_NE: EC_NOT_FORALL_TRACE_TWO_UNCOND gives, for every m0, a     *)
(*      good prime l = 1 mod p m0 outside the set with a_l <> 2 mod p.       *)
(*  (2) ML_AUT_DICT_UP, over F_p by contradiction. Without an eigenvector a  *)
(*      polynomial q over F_p in the T_l (l in s: the primes outside sp not  *)
(*      dividing M) with q(c) <> 0 kills H^1(F_p) (COHCARRIER_               *)
(*      HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR). A lift of q to *)
(*      Z maps H^1(Z) into p H^1(Z) (the kernel of the reduction of classes: *)
(*      COHCARRIER_H1_EXISTS_DIV_OF_DIVISIBLE), so H^1(Z) = n H^1(Z) for the *)
(*      kernel n of X_l |-> c l mod p, and the determinant trick gives a     *)
(*      polynomial a over Z with a(c) <> 0 mod p that kills H^1(Z)           *)
(*      (MLDICT_HECKEDATA_ANNIHILATOR, MLDICT_ANNIHILATOR_PRIME). It kills   *)
(*      H^1(C): classes over C vanish on the elements of finite order, so    *)
(*      they lie in the span of the integral classes (COHCARRIER_            *)
(*      MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO; MLDICT_        *)
(*      ANNIHILATOR_EXTEND). On the period class of the eigenform f          *)
(*      (MLPT_EIGENFORM_PERIOD_CLASS) a acts as its value at the a_l(f)      *)
(*      (MLLIFT_HECKEDATA_EIGENVECTOR): this value is 0, and it is congruent *)
(*      to a(c) modulo the maximal ideal (MLDICT_EVAL_REDUCTION). The field  *)
(*      is changed by ML_H1_EIGEN_FIELD_EXT.                                 *)
(*  (3) ML_AUT_DICT_DOWN. Over F_p (ML_H1_EIGEN_FIELD_EXT) let x be the      *)
(*      eigenvector and l1 = 1 mod M a prime outside sp with c l1 <> l1 + 1  *)
(*      mod p. x is the reduction of a class y over Z (ML_AUT_LIFT), and     *)
(*      T_l1 y - (l1 + 1) y is parabolic (COHCARRIER_HECKE_T_SUB_            *)
(*      SMUL_MEM_PARABOLIC_HOMS_TOP). A polynomial a over Z in the T_l that  *)
(*      is 0 in the Hecke algebra of the cusp forms kills the parabolic      *)
(*      classes over C: such a class is the period class of a cusp form plus *)
(*      the conjugate of one (GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA, read on  *)
(*      the carrier: MLDICT_PARABOLIC_PERIOD_DECOMPOSITION), and a acts on   *)
(*      the period class of f as on f (MLDICT_PERIOD_CLASS_POLY, from        *)
(*      MLPT_PERIOD_CLASS_HECKE); so it kills those over Z (MLDICT_HECKE_    *)
(*      POLY_PARABOLIC). Reduced modulo p: a(c) (c l1 - (l1 + 1)) x = 0, so  *)
(*      a(c) = 0 mod p (MLDICT_KERNEL_INCLUSION). The Hecke algebra          *)
(*      gamma0_hecke_algebra M sq, sq with the primes of M, is the image of  *)
(*      Z[X_l] (MLDICT_HECKE_ALGEBRA_EPIMORPHISM), so the image of the       *)
(*      kernel of X_l |-> c l mod p is a maximal ideal with p and the        *)
(*      T_l - c l in it (MLDICT_MAXIMAL_IDEAL_KERNEL_INCLUSION), and         *)
(*      GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM gives the form *)
(*      (MLDICT_RES_MODULAR_OF_MAXIMAL_IDEAL, after the proof for a curve in *)
(*      FLT/ecresmodhecke.ml).                                               *)
(*  (4) ML_AUT_DICT_EC: (1), (2), (3) at k = F_p; the bad primes of the      *)
(*      curve are finitely many.                                             *)
(*                                                                           *)
(* The first section holds ten general lemmas (polynomial rings over Z,      *)
(* Hecke data; they do not mention the carrier). No new                      *)
(* constant; the file assumes nothing. It pins the numeral priorities after  *)
(* its needs lines and restores the interface at its end.                    *)
(*                                                                           *)
(* THE NEEDS LINES. Every line is used; one name that needs it:              *)
(*   mf_genuslb.ml           GAMMA0_GENUS_FORMULA_LE_DIM_S2                  *)
(*   ml_aut_point.ml         MLPT_EIGENFORM_PERIOD_CLASS, MLPT_PERIOD_CLASS_ *)
(*                           HECKE                                           *)
(*   ml_aut_defs.ml          the constants ml_h1_eigen, ml_non_eisenstein,   *)
(*                           ml_theta_int                                    *)
(*   ml_aut_modular_defs.ml  the constant ml_res_modular                     *)
(*   mfnotions.ml            the constant ec_residually_modular_of_level     *)
(*   heckedatapoly.ml        COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_   *)
(*                           OF_NO_EIGENVECTOR                               *)
(*   cohh1torsspan.ml        COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_    *)
(*                           ORDER_APPLY_EQ_ZERO                             *)
(*   qbarclosure.ml          the constant qbar_setting                       *)
(*   Elliptic/ecdensity.ml   EC_NOT_FORALL_TRACE_TWO_UNCOND                  *)
(*   ml_aut_lift.ml          ML_AUT_LIFT, ML_H1_EIGEN_FIELD_EXT              *)
(*   cohuqtop.ml, cohcarriercomp.ml   for the order only (both are needs     *)
(*                           lines of ml_aut_lift.ml)                        *)
(* The other files that the text cites (mf_parlattice.ml:                    *)
(* GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA; mf_heckeeigenint.ml; cohparaeis.ml; *)
(* cohheckemf.ml; cohh1fg.ml) are in the closure of these lines.             *)
(* THE ORDER. These files do not pin their numeral priorities: each is       *)
(* read under the priorities that the files loaded before it have left. The  *)
(* block is arranged so that every file is read under an order of the        *)
(* priorities under which it is read when some file of the tree that needs   *)
(* it is loaded first in a fresh load. mf_genuslb.ml stands first (its       *)
(* files are read as when it is loaded alone), then ml_aut_point.ml. The     *)
(* cohomology files of ml_aut_lift.ml come before the call                   *)
(* prioritize_complex(): they are written without the complex numbers, and   *)
(* with these last in the order they parse as without them. The call         *)
(* replays the one of Multivariate/complexes.ml, under which the files of    *)
(* Elliptic/ecdensity.ml and of FLT/iaavoid.ml are read when their           *)
(* chains are loaded first (here complexes.ml is loaded long before).        *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 52 theorems of this file are kept.  *)

let ml_aut_dict_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_genuslb.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckedatapoly.ml";;
type_invention_error := false;;
needs "FLT/cohh1torsspan.ml";;
type_invention_error := false;;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "Elliptic/ecdensity.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
type_invention_error := true;;

let ml_aut_dict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The values of a polynomial at two families of points that are congruent   *)
(* modulo an ideal are congruent modulo that ideal.                          *)
(* ------------------------------------------------------------------------- *)

let MLDICT_POLY_EXTEND_CONGRUENT = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (j:B->bool) (s:J->bool) (x:J->B) y p.
        ring_homomorphism (r,r') h /\ ring_ideal r' j /\
        (!i. i IN s
             ==> x i IN ring_carrier r' /\ y i IN ring_carrier r' /\
                 ring_sub r' (x i) (y i) IN j) /\
        p IN ring_carrier(poly_ring r s)
        ==> ring_sub r' (poly_extend (r,r') h x p)
                        (poly_extend (r,r') h y p) IN j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`p:(J->num)->A`,`p:(J->num)->A`) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (s:J->bool),(r':B ring))
                      (poly_extend (r,r') h (x:J->B))`
  (LABEL_TAC "HX") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (s:J->bool),(r':B ring))
                      (poly_extend (r,r') h (y:J->B))`
  (LABEL_TAC "HY") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier r'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_EXTEND_VAR];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    STRIP_TAC THEN
    USE_THEN "HX" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    USE_THEN "HY" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    MP_TAC(ISPECL
     [`r':B ring`; `poly_extend (r:A ring,r':B ring) h (x:J->B) p`;
      `poly_extend (r:A ring,r':B ring) h (x:J->B) q`;
      `poly_extend (r:A ring,r':B ring) h (y:J->B) p`;
      `poly_extend (r:A ring,r':B ring) h (y:J->B) q`]
     (RING_RULE
       `!r (a:B) b a' b'.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          a' IN ring_carrier r /\ b' IN ring_carrier r
          ==> ring_sub r (ring_add r a b) (ring_add r a' b') =
              ring_add r (ring_sub r a a') (ring_sub r b b')`)) THEN
    REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    STRIP_TAC THEN
    USE_THEN "HX" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "HY" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MP_TAC(ISPECL
     [`r':B ring`; `poly_extend (r:A ring,r':B ring) h (x:J->B) p`;
      `poly_extend (r:A ring,r':B ring) h (x:J->B) q`;
      `poly_extend (r:A ring,r':B ring) h (y:J->B) p`;
      `poly_extend (r:A ring,r':B ring) h (y:J->B) q`]
     (RING_RULE
       `!r (a:B) b a' b'.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          a' IN ring_carrier r /\ b' IN ring_carrier r
          ==> ring_sub r (ring_mul r a b) (ring_mul r a' b') =
              ring_add r (ring_mul r a (ring_sub r b b'))
                         (ring_mul r (ring_sub r a a') b')`)) THEN
    REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL; MATCH_MP_TAC IN_RING_IDEAL_RMUL] THEN
    ASM_REWRITE_TAC[POLY_EXTEND]]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial a with integer coefficients that vanishes at points x i of   *)
(* a ring r congruent to integers c i modulo a proper ideal j that contains  *)
(* the prime p vanishes at the c i modulo p.                                 *)
(* ------------------------------------------------------------------------- *)

let MLDICT_POLY_EXTEND_PROPER_IDEAL = prove
 (`!(r:B ring) (j:B->bool) p (s:J->bool) (x:J->B) (c:J->int) a.
        prime p /\ proper_ideal r j /\ ring_of_int r (&p) IN j /\
        (!i. i IN s
             ==> x i IN ring_carrier r /\
                 ring_sub r (x i) (ring_of_int r (c i)) IN j) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,r) (ring_of_int r) x a = ring_0 r
        ==> poly_extend (integer_ring,integer_mod_ring p)
              (ring_of_int (integer_mod_ring p))
              (\i. ring_of_int (integer_mod_ring p) (c i)) a =
            ring_0(integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (r:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:B ring`; `ring_of_int (r:B ring)`; `j:B->bool`;
    `s:J->bool`; `x:J->B`; `\i:J. ring_of_int (r:B ring) (c i)`;
    `a:(J->num)->int`] MLDICT_POLY_EXTEND_CONGRUENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_ring`; `r:B ring`; `I:int->int`; `s:J->bool`;
    `c:J->int`; `ring_of_int (r:B ring)`; `a:(J->num)->int`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; INTEGER_RING; SUBSET_UNIV;
                    RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[I_O_ID] THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_SUB_LZERO; RING_OF_INT; GSYM RING_OF_INT_NEG] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:B ring`; `j:B->bool`; `p:num`;
    `--(poly_extend (integer_ring,integer_ring) I (c:J->int) a)`]
   RING_OF_INT_PROPER_IDEAL_PRIME_DIVIDES) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_ring`; `integer_mod_ring p`; `I:int->int`;
    `s:J->bool`; `c:J->int`; `ring_of_int (integer_mod_ring p)`;
    `a:(J->num)->int`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; INTEGER_RING; SUBSET_UNIV;
                    RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[I_O_ID] THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data (FLT/heckedata.ml): a module that is finitely generated        *)
(* over the ring of scalars is finitely generated over the polynomial ring   *)
(* of the data (the constants act as the scalars).                           *)
(* ------------------------------------------------------------------------- *)

let MLDICT_HECKEDATA_FINITELY_GENERATED = prove
 (`!(r:R ring) (vg:B group) (e:R->B->B) (s:J->bool) (op:J->B->B).
        module r (vg,e) /\ finitely_generated_module r (vg,e) /\
        (!i. i IN s ==> module_homomorphism r ((vg,e),(vg,e)) (op i)) /\
        (!i j x. i IN s /\ j IN s /\ x IN group_carrier vg
                 ==> op i (op j x) = op j (op i x))
        ==> finitely_generated_module (poly_ring r s)
              (vg,cohcarrier_heckedata_op_alg_hom r (vg,e) s op)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module (poly_ring (r:R ring) (s:J->bool))
      (vg:B group,cohcarrier_heckedata_op_alg_hom r (vg,e) s (op:J->B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `vg:B group`; `e:R->B->B`; `s:J->bool`; `op:J->B->B`]
     MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `vg:B group`; `e:R->B->B`; `s:J->bool`; `op:J->B->B`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "CONST" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  UNDISCH_TAC
   `finitely_generated_module (r:R ring) (vg:B group,e:R->B->B)` THEN
  REWRITE_TAC[finitely_generated_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:R ring) (s:J->bool)`;
      `(vg:B group,
        cohcarrier_heckedata_op_alg_hom (r:R ring) (vg,e) (s:J->bool)
          (op:J->B->B))`;
      `b:B->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:R`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier vg` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:R ring) (s:J->bool)`; `vg:B group`;
      `cohcarrier_heckedata_op_alg_hom (r:R ring) (vg:B group,e:R->B->B)
         (s:J->bool) (op:J->B->B)`;
      `b:B->bool`] MODULE_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "CONST" (MP_TAC o SPECL [`a:R`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (s:J->bool)`;
    `(vg:B group,
      cohcarrier_heckedata_op_alg_hom (r:R ring) (vg,e) (s:J->bool)
        (op:J->B->B))`;
    `b:B->bool`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data over a ring ro with a reduction: pl maps ro onto a field k     *)
(* with kernel generated by w, gm is a semilinear map of the data (vg,e,op)  *)
(* over ro to the data (wg,e',op') over k whose kernel is w vg. If no        *)
(* nonzero element of wg is a common eigenvector of the op' i with the       *)
(* values c i, then a polynomial a over ro with a(c) <> 0 kills vg. (Over k  *)
(* a polynomial q with q(c) <> 0 kills wg:                                   *)
(* COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR; a lift p  *)
(* of q maps vg into                                                         *)
(* w vg, so vg = n vg for the kernel n of the evaluation at c; determinant   *)
(* trick.)                                                                   *)
(* ------------------------------------------------------------------------- *)

let MLDICT_HECKEDATA_ANNIHILATOR = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) (vg:B group) (e:R->B->B)
    (wg:C group) (e':K->C->C) (s:J->bool) (op:J->B->B) (op':J->C->C)
    (gm:B->C) (c:J->K) w.
        field k /\ ring_homomorphism (ro,k) pl /\
        IMAGE pl (ring_carrier ro) = ring_carrier k /\
        module ro (vg,e) /\ finitely_generated_module ro (vg,e) /\
        module k (wg,e') /\ finitely_generated_module k (wg,e') /\
        (!i. i IN s ==> module_homomorphism ro ((vg,e),(vg,e)) (op i)) /\
        (!i j x. i IN s /\ j IN s /\ x IN group_carrier vg
                 ==> op i (op j x) = op j (op i x)) /\
        (!i. i IN s ==> module_homomorphism k ((wg,e'),(wg,e')) (op' i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier wg
                 ==> op' i (op' j y) = op' j (op' i y)) /\
        group_homomorphism (vg,wg) gm /\
        (!a x. a IN ring_carrier ro /\ x IN group_carrier vg
               ==> gm(e a x) = e' (pl a) (gm x)) /\
        (!i x. i IN s /\ x IN group_carrier vg
               ==> gm(op i x) = op' i (gm x)) /\
        (!i. i IN s ==> c i IN ring_carrier k) /\
        w IN ring_carrier ro /\ pl w = ring_0 k /\
        (!x. x IN group_carrier vg /\ gm x = group_id wg
             ==> ?y. y IN group_carrier vg /\ x = e w y) /\
        (!v. v IN group_carrier wg /\ (!i. i IN s ==> op' i v = e' (c i) v)
             ==> v = group_id wg)
        ==> ?a. a IN ring_carrier(poly_ring ro s) /\
                ~(poly_extend (ro,k) pl c a = ring_0 k) /\
                !x. x IN group_carrier vg
                    ==> cohcarrier_heckedata_op_alg_hom ro (vg,e) s op a x =
                        group_id vg`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 17 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KER") (LABEL_TAC "NOEIG")) THEN
  SUBGOAL_THEN `!x. x IN group_carrier vg ==> (gm:B->C) x IN group_carrier wg`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (vg:B group,wg:C group) gm` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (ro:R ring) (s:J->bool),(k:K ring))
                      (poly_extend (ro,k) pl (c:J->K))`
  (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (poly_ring (ro:R ring) (s:J->bool))
      (vg:B group,cohcarrier_heckedata_op_alg_hom ro (vg,e) s (op:J->B->B))`
  (LABEL_TAC "PMOD") THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `vg:B group`; `e:R->B->B`; `s:J->bool`; `op:J->B->B`]
     MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `wg:C group`; `e':K->C->C`; `s:J->bool`; `op':J->C->C`;
    `c:J->K`]
   COHCARRIER_HECKEDATA_EXISTS_ANNIHILATOR_POLY_OF_NO_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "NOEIG" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(J->num)->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "QKILL")))) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `s:J->bool`; `q:(J->num)->K`]
   POLY_RING_LIFT_SURJECTIVE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(J->num)->R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(poly_extend (ro:R ring,k:K ring) pl (c:J->K) p = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `k:K ring`; `k:K ring`; `pl:R->K`; `I:K->K`;
      `c:J->K`; `p:(J->num)->R`] POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg
        ==> ?y. y IN group_carrier vg /\
                cohcarrier_heckedata_op_alg_hom (ro:R ring)
                  (vg:B group,e:R->B->B) (s:J->bool) (op:J->B->B) p x =
                e (w:R) y`
  (LABEL_TAC "DIV") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "KER" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "PMOD" (MP_TAC o SPECL [`p:(J->num)->R`; `x:B`] o
        MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `k:K ring`; `pl:R->K`; `vg:B group`; `e:R->B->B`;
      `wg:C group`; `e':K->C->C`; `s:J->bool`; `op:J->B->B`;
      `op':J->C->C`; `gm:B->C`]
     COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`p:(J->num)->R`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "QKILL" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `vg:B group`; `e:R->B->B`; `s:J->bool`; `op:J->B->B`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "OPS") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "CONST")))) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `s:J->bool`; `c:J->K`;
    `p:(J->num)->R`; `w:R`] MLLIFT_KERNEL_ELEMENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cohcarrier_heckedata_mtheta] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring (ro:R ring) (s:J->bool))
     (cohcarrier_heckedata_mtheta ro s (k:K ring) pl (c:J->K))`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
    MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    USE_THEN "PE" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (poly_ring (ro:R ring) (s:J->bool))
      (vg:B group,cohcarrier_heckedata_op_alg_hom ro (vg,e) s (op:J->B->B))
      (cohcarrier_heckedata_mtheta ro s (k:K ring) pl (c:J->K))
      (group_carrier vg) = group_carrier vg`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SUBSET THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "DIV" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e:R->B->B) w y1 IN group_carrier vg` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ro:R ring`; `vg:B group`; `e:R->B->B`]
        MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`poly_ring (ro:R ring) (s:J->bool)`; `vg:B group`;
      `cohcarrier_heckedata_op_alg_hom (ro:R ring) (vg:B group,e:R->B->B)
         (s:J->bool) (op:J->B->B)`;
      `ring_mul (poly_ring (ro:R ring) (s:J->bool)) (poly_const ro c0) p`;
      `poly_const (ro:R ring) (ring_mul ro c0 w):(J->num)->R`;
      `y:B`; `y1:B`] MLLIFT_MODULE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; POLY_CONST] THEN
      REMOVE_THEN "OPS" (MP_TAC o SPECL
       [`poly_const (ro:R ring) c0:(J->num)->R`; `p:(J->num)->R`;
        `y:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "CONST" (fun th ->
        MP_TAC(SPECL [`c0:R`; `(e:R->B->B) w y1`] th) THEN
        MP_TAC(SPECL [`ring_mul (ro:R ring) c0 w`; `y1:B`] th)) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`ro:R ring`; `vg:B group`; `e:R->B->B`]
        MODULE_MUL_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`poly_ring (ro:R ring) (s:J->bool)`;
        `(vg:B group,
          cohcarrier_heckedata_op_alg_hom (ro:R ring) (vg,e) (s:J->bool)
            (op:J->B->B))`;
        `cohcarrier_heckedata_mtheta (ro:R ring) (s:J->bool) (k:K ring)
           pl (c:J->K)`;
        `group_carrier (vg:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (ro:R ring) (s:J->bool)`; `vg:B group`;
    `cohcarrier_heckedata_op_alg_hom (ro:R ring) (vg:B group,e:R->B->B)
       (s:J->bool) (op:J->B->B)`;
    `cohcarrier_heckedata_mtheta (ro:R ring) (s:J->bool) (k:K ring)
       pl (c:J->K)`] MODULE_DETERMINANT_TRICK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLDICT_HECKEDATA_FINITELY_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(J->num)->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[cohcarrier_heckedata_mtheta; ring_kernel; IN_ELIM_THM] THEN
  USE_THEN "PE" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_1; RING_SUB_EQ_0; POLY_EXTEND]) THEN
  STRIP_TAC THEN EXISTS_TAC `a:(J->num)->R` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data and a semilinear map gm of the data (vg,e,op) over ro to the   *)
(* data (wg,e',op') over r' (along h : ro -> r'): a polynomial a over ro     *)
(* that kills vg kills, in the form h o a, the span of gm(vg) in wg.         *)
(* ------------------------------------------------------------------------- *)

let MLDICT_HECKEDATA_KERNEL_SPAN = prove
 (`!(ro:R ring) (r':K ring) (h:R->K) (vg:B group) (e:R->B->B)
    (wg:C group) (e':K->C->C) (s:J->bool) (op:J->B->B) (op':J->C->C)
    (gm:B->C) a z.
        ring_homomorphism (ro,r') h /\
        module ro (vg,e) /\ module r' (wg,e') /\
        (!i. i IN s ==> module_homomorphism ro ((vg,e),(vg,e)) (op i)) /\
        (!i j x. i IN s /\ j IN s /\ x IN group_carrier vg
                 ==> op i (op j x) = op j (op i x)) /\
        (!i. i IN s ==> module_homomorphism r' ((wg,e'),(wg,e')) (op' i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier wg
                 ==> op' i (op' j y) = op' j (op' i y)) /\
        group_homomorphism (vg,wg) gm /\
        (!b x. b IN ring_carrier ro /\ x IN group_carrier vg
               ==> gm(e b x) = e' (h b) (gm x)) /\
        (!i x. i IN s /\ x IN group_carrier vg
               ==> gm(op i x) = op' i (gm x)) /\
        a IN ring_carrier(poly_ring ro s) /\
        (!x. x IN group_carrier vg
             ==> cohcarrier_heckedata_op_alg_hom ro (vg,e) s op a x =
                 group_id vg) /\
        z IN module_span r' (wg,e') (IMAGE gm (group_carrier vg))
        ==> cohcarrier_heckedata_op_alg_hom r' (wg,e') s op' (h o a) z =
            group_id wg`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KILL") MP_TAC) THEN
  SUBGOAL_THEN `((h:R->K) o (a:(J->num)->R)) IN ring_carrier(poly_ring r' s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `ro:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r':K ring`; `wg:C group`; `e':K->C->C`; `s:J->bool`; `op':J->C->C`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(h:R->K) o (a:(J->num)->R)` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `ph = cohcarrier_heckedata_op_alg_hom (r':K ring) (wg:C group,e':K->C->C)
           (s:J->bool) (op':J->C->C) ((h:R->K) o (a:(J->num)->R))` THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!t. u SUBSET t /\ (!x:C. x IN t ==> P x) ==> z IN u ==> P z`) THEN
  EXISTS_TAC `group_kernel (wg:C group,wg) (ph:C->C)` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[group_kernel; IN_ELIM_THM]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule] THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:K`; `x:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r':K ring`; `wg:C group`; `e':K->C->C`] MODULE_SMUL) THEN
    MP_TAC(ISPECL [`r':K ring`; `wg:C group`; `e':K->C->C`]
      MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `y:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `y:C`)) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `r':K ring`; `h:R->K`; `vg:B group`; `e:R->B->B`;
    `wg:C group`; `e':K->C->C`; `s:J->bool`; `op:J->B->B`;
    `op':J->C->C`; `gm:B->C`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:(J->num)->R`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "KILL" (fun th -> ASM_SIMP_TAC[th]) THEN
  UNDISCH_TAC `group_homomorphism (vg:B group,wg:C group) gm` THEN
  SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism h acts on the coefficients of the constant and the    *)
(* variable polynomials in the obvious way.                                  *)
(* ------------------------------------------------------------------------- *)

let MLDICT_POLY_CONST_VAR_COMPOSE = prove
 (`!(r:A ring) (r':B ring) (h:A->B).
        ring_homomorphism (r,r') h
        ==> (!c. h o (poly_const r c:(J->num)->A) = poly_const r' (h c)) /\
            (!i:J. h o poly_var r i = poly_var r' i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REWRITE_TAC[poly_const; poly_var; FUN_EQ_THM; o_THM] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data (wg,e',op') over r' and a ring ha of maps of a type D with a   *)
(* homomorphism ev from the polynomial ring over r: a map per of a stable    *)
(* part cu of D into wg that intertwines the constants and the variables,    *)
(* and is additive in the operator, intertwines every polynomial: (h o a)    *)
(* acts on per f as per (ev a f). (Used for the period map of cusp forms     *)
(* into H^1 and the Hecke algebra.)                                          *)
(* ------------------------------------------------------------------------- *)

let MLDICT_HECKEDATA_INTERTWINE = prove
 (`!(r:R ring) (r':K ring) (h:R->K) (ha:(D->D)ring)
    (ev:((J->num)->R)->D->D) (wg:C group) (e':K->C->C) (s:J->bool)
    (op':J->C->C) (cu:D->bool) (per:D->C).
        ring_homomorphism (r,r') h /\
        ring_homomorphism (poly_ring r s,ha) ev /\
        module r' (wg,e') /\
        (!i. i IN s ==> module_homomorphism r' ((wg,e'),(wg,e')) (op' i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier wg
                 ==> op' i (op' j y) = op' j (op' i y)) /\
        (!f. cu f ==> per f IN group_carrier wg) /\
        (!t f. t IN ring_carrier ha /\ cu f ==> cu (t f)) /\
        (!c f. c IN ring_carrier r /\ cu f
               ==> e' (h c) (per f) = per (ev (poly_const r c) f)) /\
        (!i f. i IN s /\ cu f
               ==> op' i (per f) = per (ev (poly_var r i) f)) /\
        (!t1 t2 f. t1 IN ring_carrier ha /\ t2 IN ring_carrier ha /\ cu f
                   ==> group_mul wg (per (t1 f)) (per (t2 f)) =
                       per (ring_add ha t1 t2 f)) /\
        (!t1 t2 f. t1 IN ring_carrier ha /\ t2 IN ring_carrier ha /\ cu f
                   ==> ring_mul ha t1 t2 f = t1 (t2 f))
        ==> !a. a IN ring_carrier(poly_ring r s)
                ==> !f. cu f
                        ==> cohcarrier_heckedata_op_alg_hom r' (wg,e') s op'
                              (h o a) (per f) =
                            per (ev a f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "EV") MP_TAC) THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "STAB") (CONJUNCTS_THEN2
   (LABEL_TAC "HC") (CONJUNCTS_THEN2 (LABEL_TAC "HV")
     (CONJUNCTS_THEN2 (LABEL_TAC "HA") (LABEL_TAC "HM"))))) THEN
  MP_TAC(ISPECL
   [`r':K ring`; `wg:C group`; `e':K->C->C`; `s:J->bool`; `op':J->C->C`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "OPS")
   (CONJUNCTS_THEN2 (LABEL_TAC "VAR") (LABEL_TAC "CONST")))) THEN
  MP_TAC(ISPECL [`r:R ring`; `r':K ring`; `h:R->K`]
    MLDICT_POLY_CONST_VAR_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `r':K ring`; `h:R->K`; `s:J->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "HP") THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:R ring) (s:J->bool))
        ==> (h:R->K) o p IN ring_carrier(poly_ring r' s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:R ring) (s:J->bool))
        ==> (ev:((J->num)->R)->D->D) p IN ring_carrier ha`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:R` THEN DISCH_TAC THEN X_GEN_TAC `f:D` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "CONST" (MP_TAC o SPECL [`(h:R->K) c`; `(per:D->C) f`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "HC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN X_GEN_TAC `f:D` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "VAR" (MP_TAC o SPECL [`i:J`; `(per:D->C) f`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "HV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->R`; `q:(J->num)->R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "IHP") (LABEL_TAC "IHQ")))) THEN
    X_GEN_TAC `f:D` THEN DISCH_TAC THEN
    USE_THEN "HP" (MP_TAC o SPECL [`p:(J->num)->R`; `q:(J->num)->R`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "OPS" (MP_TAC o SPECL
     [`(h:R->K) o (p:(J->num)->R)`; `(h:R->K) o (q:(J->num)->R)`;
      `(per:D->C) f`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    USE_THEN "IHP" (MP_TAC o SPEC `f:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "IHQ" (MP_TAC o SPEC `f:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "HA" (MP_TAC o SPECL
     [`(ev:((J->num)->R)->D->D) p`; `(ev:((J->num)->R)->D->D) q`;
      `f:D`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "EV" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->R`; `q:(J->num)->R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "IHP") (LABEL_TAC "IHQ")))) THEN
    X_GEN_TAC `f:D` THEN DISCH_TAC THEN
    USE_THEN "HP" (MP_TAC o SPECL [`p:(J->num)->R`; `q:(J->num)->R`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "OPS" (MP_TAC o SPECL
     [`(h:R->K) o (p:(J->num)->R)`; `(h:R->K) o (q:(J->num)->R)`;
      `(per:D->C) f`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(cu:D->bool) ((ev:((J->num)->R)->D->D) q f)`
    ASSUME_TAC THENL
     [USE_THEN "STAB" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "IHQ" (MP_TAC o SPEC `f:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "IHP" (MP_TAC o SPEC `(ev:((J->num)->R)->D->D) q f`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    USE_THEN "EV" (MP_TAC o SPECL [`p:(J->num)->R`; `q:(J->num)->R`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "HM" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation of integer polynomials at a family x of a ring r: it is a  *)
(* homomorphism, the natural numbers go to the natural numbers of r, and     *)
(* X_i - n goes to x i - n.                                                  *)
(* ------------------------------------------------------------------------- *)

let MLDICT_POLY_EXTEND_VAR_SUB = prove
 (`!(r:B ring) (s:J->bool) (x:J->B).
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_homomorphism (poly_ring integer_ring s,r)
              (poly_extend (integer_ring,r) (ring_of_int r) x) /\
            (!n. poly_extend (integer_ring,r) (ring_of_int r) x
                   (ring_of_num (poly_ring integer_ring s) n) =
                 ring_of_num r n) /\
            (!i n. i IN s
                   ==> ring_sub (poly_ring integer_ring s)
                         (poly_var integer_ring i)
                         (ring_of_int (poly_ring integer_ring s) n) IN
                       ring_carrier(poly_ring integer_ring s) /\
                       poly_extend (integer_ring,r) (ring_of_int r) x
                        (ring_sub (poly_ring integer_ring s)
                          (poly_var integer_ring i)
                          (ring_of_int (poly_ring integer_ring s) n)) =
                       ring_sub r (x i) (ring_of_int r n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring integer_ring (s:J->bool),(r:B ring))
      (poly_extend (integer_ring,r) (ring_of_int r) (x:J->B))`
  (LABEL_TAC "HOM") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "HOM" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "HOM" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:J`; `n:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_var integer_ring (i:J) IN
    ring_carrier(poly_ring integer_ring s) /\
    ring_of_int (poly_ring integer_ring (s:J->bool)) n IN
    ring_carrier(poly_ring integer_ring s)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_VAR; RING_OF_INT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  USE_THEN "HOM" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_VAR THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Two epimorphisms f and h of a ring r, the second onto a field, with the   *)
(* kernel of f inside the kernel of h: the image under f of the kernel of h  *)
(* is a maximal ideal.                                                       *)
(* ------------------------------------------------------------------------- *)

let MLDICT_MAXIMAL_IDEAL_KERNEL_INCLUSION = prove
 (`!(r:A ring) (r1:B ring) (k:K ring) (f:A->B) (h:A->K).
        ring_epimorphism (r,r1) f /\ ring_epimorphism (r,k) h /\ field k /\
        (!a. a IN ring_carrier r /\ f a = ring_0 r1 ==> h a = ring_0 k)
        ==> ?m. maximal_ideal r1 m /\
                !a. a IN ring_carrier r /\ h a = ring_0 k ==> f a IN m`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (f:A->B) (ring_kernel (r,(k:K ring)) (h:A->K))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The natural numbers that divide a nonzero integer are finitely many.      *)
(* ------------------------------------------------------------------------- *)

let MLDICT_FINITE_INT_DIVISORS = prove
 (`!d:int. ~(d = &0) ==> FINITE {l:num | (&l:int) divides d}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `abs(d:int)` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{l:num | l <= n}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `l:num` THEN DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE]);;

(* ========================================================================= *)
(* Systems given by integers (ml_theta_int k c: the value c l at T_l, the    *)
(* value 1 at the diamonds).                                                 *)
(* ========================================================================= *)

let MLDICT_THETA_INT_INL = prove
 (`!(k:K ring) (c:num->int) l.
        ml_theta_int k c (INL l) = ring_of_int k (c l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_theta_int] THEN
  SUBGOAL_THEN `?l':num. (INL l:num+int) = INL l'`
   (fun th -> REWRITE_TAC[th; OUTL]) THEN
  MESON_TAC[]);;

let MLDICT_THETA_INT_CARRIER = prove
 (`!(k:K ring) (c:num->int) t. ml_theta_int k c t IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_theta_int] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT; RING_1]);;

let MLDICT_THETA_INT_COMPOSE = prove
 (`!(k:K ring) p (c:num->int).
        ring_char k = p
        ==> ring_of_int k o ml_theta_int (integer_mod_ring p) c =
            ml_theta_int k c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ml_theta_int] THEN
  X_GEN_TAC `t:num+int` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGER_MOD_RING; INTEGER_MOD_RING_OF_INT; RING_OF_INT_REM;
              RING_OF_INT_1]);;

(* ========================================================================= *)
(* ML_AUT_NE: the system of an elliptic curve whose mod p representation is  *)
(* irreducible is not Eisenstein (for every m0 a good prime l = 1 mod p m0   *)
(* outside sp with a_l <> 2 mod p: EC_NOT_FORALL_TRACE_TWO_UNCOND).          *)
(* ========================================================================= *)

let ML_AUT_NE = prove
 (`!(kq:Q ring) w p (k:K ring) (sp:num->bool).
     qbar_setting kq /\ prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,w) = &0) /\ ec_mod_rep_irreducible kq w p /\
     FINITE sp /\ field k /\ ring_char k = p
     ==> ml_non_eisenstein k sp (ml_theta_int k (ec_ap w))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`; `p:num`; `k:K ring`;
    `sp:num->bool`] THEN
  REWRITE_TAC[qbar_setting; ec_mod_rep_irreducible; ml_non_eisenstein] THEN
  STRIP_TAC THEN X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kq:Q ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`; `p:num`;
    `m0:num`; `sp:num->bool`] EC_NOT_FORALL_TRACE_TWO_UNCOND) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[MLDICT_THETA_INT_INL; ec_ap] THEN
  ABBREV_TAC
   `t0 = ec_trace(integer_mod_ring l,a1 rem &l,a2 rem &l,a3 rem &l,
                  a4 rem &l,a6 rem &l)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(l == 1) (mod (p * m0))` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((t0:int == &2) (mod &p))` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  UNDISCH_TAC `(l == 1) (mod (p * m0))` THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* ML_RES_MODULAR_EC: ec_residually_modular_of_level, the residual           *)
(* modularity of a curve, is the general notion at the system ec_ap w and    *)
(* the set of the bad primes and p.                                          *)
(* ========================================================================= *)

let ML_RES_MODULAR_EC = prove
 (`!w p M. ec_residually_modular_of_level w p M <=>
           ml_res_modular p M {l | ~ec_good_prime_for w l \/ l = p}
             (ec_ap w)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN {l | ~ec_good_prime_for w l \/ l = p}) /\
        ~(l divides M) <=>
        prime l /\ ec_good_prime_for w l /\ ~(l divides M) /\ ~(l = p)`
   (fun th -> REWRITE_TAC[ec_residually_modular_of_level; ml_res_modular;
                          th]) THEN
  GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT);;

(* ========================================================================= *)
(* The Hecke operators T_l (l in a set s of primes not dividing M) as Hecke  *)
(* data on H^1(Gamma_H(M), r): commuting module endomorphisms, compatible    *)
(* with every change of coefficients.                                        *)
(* ========================================================================= *)

let MLDICT_HECKE_HYPS = prove
 (`!(r:R ring) M (H:int->bool) (s:num->bool).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. l IN s ==> prime l /\ ~(l divides M))
        ==> module r (cohcarrier_h1 M H (ring_module r)) /\
            (!l. l IN s
                 ==> module_homomorphism r
                      (cohcarrier_h1 M H (ring_module r),
                       cohcarrier_h1 M H (ring_module r))
                      (cohcarrier_hecke_t M H l (ring_module r))) /\
            (!l l' x.
                l IN s /\ l' IN s /\
                x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                ==> cohcarrier_hecke_t M H l (ring_module r)
                      (cohcarrier_hecke_t M H l' (ring_module r) x) =
                    cohcarrier_hecke_t M H l' (ring_module r)
                      (cohcarrier_hecke_t M H l (ring_module r) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLLIFT_HECKE_T_HOMOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_HECKE_T_COMM THEN EXISTS_TAC `{}:num->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL MLLIFT_GENS)) THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY]]);;

let MLDICT_COEFF_MAP_HYPS = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) M (H:int->bool) (s:num->bool).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. l IN s ==> prime l /\ ~(l divides M)) /\
        ring_homomorphism (ro,k) pl
        ==> group_homomorphism
              (FST(cohcarrier_h1 M H (ring_module ro)),
               FST(cohcarrier_h1 M H (ring_module k)))
              (cohcarrier_coeff_map M H pl) /\
            (!a x. a IN ring_carrier ro /\
                   x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
                   ==> cohcarrier_coeff_map M H pl
                         (SND(cohcarrier_h1 M H (ring_module ro)) a x) =
                       SND(cohcarrier_h1 M H (ring_module k)) (pl a)
                         (cohcarrier_coeff_map M H pl x)) /\
            (!l x. l IN s /\
                   x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
                   ==> cohcarrier_coeff_map M H pl
                         (cohcarrier_hecke_t M H l (ring_module ro) x) =
                       cohcarrier_hecke_t M H l (ring_module k)
                         (cohcarrier_coeff_map M H pl x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module (ro:R ring)),FST(ring_module (k:K ring))) (pl:R->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `k:K ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    MAP_EVERY X_GEN_TAC [`a:R`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN EXISTS_TAC `ro:R ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_HECKE_T THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `k:K ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ]]);;

let MLDICT_REDUCTION = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) M (H:int->bool) (s:num->bool) p y.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. l IN s ==> prime l /\ ~(l divides M)) /\
        ring_homomorphism (ro,k) pl /\
        p IN ring_carrier(poly_ring ro s) /\
        y IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
        ==> cohcarrier_coeff_map M H pl
              (cohcarrier_heckedata_op_alg_hom ro
                 (cohcarrier_h1 M H (ring_module ro)) s
                 (\l. cohcarrier_hecke_t M H l (ring_module ro)) p y) =
            cohcarrier_heckedata_op_alg_hom k
              (cohcarrier_h1 M H (ring_module k)) s
              (\l. cohcarrier_hecke_t M H l (ring_module k)) (pl o p)
              (cohcarrier_coeff_map M H pl y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:num`; `H:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `M:num`; `H:int->bool`;
    `s:num->bool`] MLDICT_COEFF_MAP_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`;
    `FST(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (ro:R ring)))`;
    `FST(cohcarrier_h1 M H (ring_module (k:K ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (k:K ring)))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M H l (ring_module (ro:R ring))`;
    `\l. cohcarrier_hecke_t M H l (ring_module (k:K ring))`;
    `cohcarrier_coeff_map M H (pl:R->K)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:(num->num)->R`; `y:int^2^2->R`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let MLDICT_H1_FINITELY_GENERATED = prove
 (`!(r:R ring) M (H:int->bool).
        noetherian_ring r /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M)
        ==> finitely_generated_module r (cohcarrier_h1 M H (ring_module r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `FST(ring_module (r:R ring))`;
    `SND(ring_module (r:R ring))`] COHCARRIER_H1_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* If no nonzero class of H^1(Gamma_H(M), F_p) is an eigenvector of the T_l  *)
(* (l in s) with the values c l mod p, a polynomial a with integer           *)
(* coefficients in the T_l with a(c) <> 0 mod p kills H^1(Gamma_H(M), Z)     *)
(* (MLDICT_HECKEDATA_ANNIHILATOR for Z -> F_p; the kernel of the reduction   *)
(* of classes is p H^1: COHCARRIER_H1_EXISTS_DIV_OF_DIVISIBLE).              *)
(* ------------------------------------------------------------------------- *)

let MLDICT_ANNIHILATOR_PRIME = prove
 (`!M (H:int->bool) p (s:num->bool) (c:num->int).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        prime p /\ (!l. l IN s ==> prime l /\ ~(l divides M)) /\
        (!v. v IN group_carrier
                   (FST(cohcarrier_h1 M H
                         (ring_module(integer_mod_ring p)))) /\
             (!l. l IN s
                  ==> cohcarrier_hecke_t M H l
                        (ring_module(integer_mod_ring p)) v =
                      SND(cohcarrier_h1 M H
                            (ring_module(integer_mod_ring p)))
                         (ring_of_int (integer_mod_ring p) (c l)) v)
             ==> v = group_id
                      (FST(cohcarrier_h1 M H
                            (ring_module(integer_mod_ring p)))))
        ==> ?a. a IN ring_carrier(poly_ring integer_ring s) /\
                ~(poly_extend (integer_ring,integer_mod_ring p)
                    (ring_of_int (integer_mod_ring p))
                    (\l. ring_of_int (integer_mod_ring p) (c l)) a =
                  ring_0(integer_mod_ring p)) /\
                !x. x IN group_carrier
                          (FST(cohcarrier_h1 M H (ring_module integer_ring)))
                    ==> cohcarrier_heckedata_op_alg_hom integer_ring
                          (cohcarrier_h1 M H (ring_module integer_ring)) s
                          (\l. cohcarrier_hecke_t M H l
                                 (ring_module integer_ring)) a x =
                        group_id
                          (FST(cohcarrier_h1 M H
                                (ring_module integer_ring)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "NOEIG") THEN
  SUBGOAL_THEN
   `field (integer_mod_ring p) /\
    ring_homomorphism (integer_ring,integer_mod_ring p)
                      (ring_of_int (integer_mod_ring p)) /\
    IMAGE (ring_of_int (integer_mod_ring p)) (ring_carrier integer_ring) =
    ring_carrier(integer_mod_ring p) /\
    ring_of_int (integer_mod_ring p) (&p) = ring_0(integer_mod_ring p) /\
    (&p:int) IN ring_carrier integer_ring /\
    noetherian_ring integer_ring /\ noetherian_ring (integer_mod_ring p)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; RING_OF_INT_EQ_0;
                    RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                    INTEGER_MOD_RING_CHAR; INT_DIVIDES_REFL;
                    INTEGER_RING; IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` RING_EPIMORPHISM_INTEGER_MOD_RING) THEN
      SIMP_TAC[ring_epimorphism; INTEGER_RING];
      MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN REWRITE_TAC[PID_INTEGER_RING];
      MATCH_MP_TAC FIELD_IMP_NOETHERIAN_RING THEN
      ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `M:num`; `H:int->bool`; `s:num->bool`]
   MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring p`;
    `ring_of_int (integer_mod_ring p)`; `M:num`; `H:int->bool`;
    `s:num->bool`] MLDICT_COEFF_MAP_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`]
    MLDICT_H1_FINITELY_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `M:num`; `H:int->bool`]
    MLDICT_H1_FINITELY_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
              (FST(cohcarrier_h1 M H (ring_module integer_ring))) /\
        cohcarrier_coeff_map M H (ring_of_int (integer_mod_ring p)) x =
        group_id(FST(cohcarrier_h1 M H (ring_module(integer_mod_ring p))))
        ==> ?y. y IN group_carrier
                      (FST(cohcarrier_h1 M H (ring_module integer_ring))) /\
                x = SND(cohcarrier_h1 M H (ring_module integer_ring)) (&p) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RED")) THEN
    MATCH_MP_TAC COHCARRIER_H1_EXISTS_DIV_OF_DIVISIBLE THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING] THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "RED" (MP_TAC o C AP_THM `z:int^2^2`) THEN
    ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                    o_THM; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                    INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING] THEN
    REWRITE_TAC[INT_REM_EQ_0; int_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring p`;
    `ring_of_int (integer_mod_ring p)`;
    `FST(cohcarrier_h1 M H (ring_module integer_ring))`;
    `SND(cohcarrier_h1 M H (ring_module integer_ring))`;
    `FST(cohcarrier_h1 M H (ring_module(integer_mod_ring p)))`;
    `SND(cohcarrier_h1 M H (ring_module(integer_mod_ring p)))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M H l (ring_module integer_ring)`;
    `\l. cohcarrier_hecke_t M H l (ring_module(integer_mod_ring p))`;
    `cohcarrier_coeff_map M H (ring_of_int (integer_mod_ring p))`;
    `\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)`;
    `&p:int`] MLDICT_HECKEDATA_ANNIHILATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN USE_THEN "NOEIG" ACCEPT_TAC;
    REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Classes with values in an integral domain of characteristic 0 vanish on   *)
(* the elements of finite order, so they lie in the span of the integral     *)
(* classes                                                                   *)
(* (COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO), and a  *)
(* polynomial in the T_l that kills H^1(Gamma_H(M), Z) kills H^1(Gamma_H(M), *)
(* r).                                                                       *)
(* ------------------------------------------------------------------------- *)

let MLDICT_H1_TORSION_VALUE = prove
 (`!(r:R ring) M (H:int->bool) x z n.
        H subgroup_of unit_group(integer_mod_ring M) /\
        integral_domain r /\ ring_char r = 0 /\
        x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
        z IN cohcarrier_gamma_h M H /\ 0 < n /\
        group_pow (special_linear_group integer_ring) z n =
        group_id (special_linear_group integer_ring)
        ==> x z = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:int^2^2->R) z IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `ring_module (r:R ring)`;
      `x:int^2^2->R`; `z:int^2^2`] MLLIFT_H1_VALUES) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `ring_module (r:R ring)`]
   MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:int^2^2->R`) THEN
  ASM_REWRITE_TAC[RING_MODULE_FST_SND] THEN
  DISCH_THEN(LABEL_TAC "HOM" o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "HOM" (MP_TAC o SPECL [`z:int^2^2`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  USE_THEN "HOM" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; INTEGRAL_DOMAIN_MUL_EQ_0;
               RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
  ASM_MESON_TAC[LT_REFL]);;

let MLDICT_H1_SPAN_INTEGRAL = prove
 (`!(r:R ring) M (H:int->bool) x.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        integral_domain r /\ ring_char r = 0 /\
        x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
        ==> x IN module_span r (cohcarrier_h1 M H (ring_module r))
                  (IMAGE (cohcarrier_coeff_map M H (ring_of_int r))
                         (group_carrier
                           (FST(cohcarrier_h1 M H
                                 (ring_module integer_ring)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `x:int^2^2->R`]
    COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC MLDICT_H1_TORSION_VALUE THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM SIMPLE_IMAGE; cohcarrier_coeff_map; o_DEF]);;

let MLDICT_ANNIHILATOR_EXTEND = prove
 (`!(r:R ring) M (H:int->bool) (s:num->bool) a z.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!l. l IN s ==> prime l /\ ~(l divides M)) /\
        integral_domain r /\ ring_char r = 0 /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        (!x. x IN group_carrier
                   (FST(cohcarrier_h1 M H (ring_module integer_ring)))
             ==> cohcarrier_heckedata_op_alg_hom integer_ring
                   (cohcarrier_h1 M H (ring_module integer_ring)) s
                   (\l. cohcarrier_hecke_t M H l (ring_module integer_ring))
                   a x =
                 group_id
                   (FST(cohcarrier_h1 M H (ring_module integer_ring)))) /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
        ==> cohcarrier_heckedata_op_alg_hom r
              (cohcarrier_h1 M H (ring_module r)) s
              (\l. cohcarrier_hecke_t M H l (ring_module r))
              (ring_of_int r o a) z =
            group_id(FST(cohcarrier_h1 M H (ring_module r)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KILL") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:R ring`; `ring_of_int (r:R ring)`; `M:num`;
    `H:int->bool`; `s:num->bool`] MLDICT_COEFF_MAP_HYPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `z:int^2^2->R`]
    MLDICT_H1_SPAN_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:R ring`; `ring_of_int (r:R ring)`;
    `FST(cohcarrier_h1 M H (ring_module integer_ring))`;
    `SND(cohcarrier_h1 M H (ring_module integer_ring))`;
    `FST(cohcarrier_h1 M H (ring_module (r:R ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M H l (ring_module integer_ring)`;
    `\l. cohcarrier_hecke_t M H l (ring_module (r:R ring))`;
    `cohcarrier_coeff_map M H (ring_of_int (r:R ring))`;
    `a:(num->num)->int`; `z:int^2^2->R`]
   MLDICT_HECKEDATA_KERNEL_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    USE_THEN "KILL" ACCEPT_TAC;
    REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* ML_AUT_DICT_UP: the system of an eigenform modulo a maximal ideal over p  *)
(* occurs in H^1(Gamma_0(M), k), k any field of characteristic p. Over F_p   *)
(* by contradiction: otherwise a polynomial a over Z in the T_l with a(c)    *)
(* <> 0 mod p kills H^1(Z), hence H^1(C), hence the period class of the      *)
(* form, on which it acts by its value at the a_l(f); this value is 0 and    *)
(* congruent to a(c) modulo the maximal ideal. Then the field is changed.    *)
(* ========================================================================= *)

let MLDICT_PARABOLIC_IN_H1 = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) z.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo /\
        z IN period_parabolic_homs (cohcarrier_gamma_h M H) mo
        ==> z IN group_carrier(FST(cohcarrier_h1 M H mo))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `mo:B group#(R->B->B)`]
   MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `(z:int^2^2->B) IN period_parabolic_homs (cohcarrier_gamma_h M H)
                        (mo:B group#(R->B->B))` THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLDICT_RING_OF_INTEGERS_COMPLEX = prove
 (`(!n. ring_of_int (ring_of_integers complex_ring) n = Cx(real_of_int n)) /\
   ring_0 (ring_of_integers complex_ring) = Cx(&0) /\
   ring_homomorphism (ring_of_integers complex_ring,complex_ring) I`,
  REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED;
              COMPLEX_RING_OF_INT; CONJUNCT2 SUBRING_GENERATED;
              COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I]);;

let MLDICT_EVAL_REDUCTION = prove
 (`!p (mi:complex->bool) (s:num->bool) (qf:num->complex) (c:num->int) a.
        prime p /\ maximal_ideal (ring_of_integers complex_ring) mi /\
        Cx(&p) IN mi /\
        (!l. l IN s
             ==> qf l IN ring_carrier(ring_of_integers complex_ring) /\
                 ring_sub (ring_of_integers complex_ring) (qf l)
                          (Cx(real_of_int(c l))) IN mi) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,complex_ring) (ring_of_int complex_ring)
                    qf a = Cx(&0)
        ==> poly_extend (integer_ring,integer_mod_ring p)
              (ring_of_int (integer_mod_ring p))
              (\l. ring_of_int (integer_mod_ring p) (c l)) a =
            ring_0(integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers complex_ring`; `mi:complex->bool`; `p:num`;
    `s:num->bool`; `qf:num->complex`; `c:num->int`; `a:(num->num)->int`]
   MLDICT_POLY_EXTEND_PROPER_IDEAL) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; MLDICT_RING_OF_INTEGERS_COMPLEX;
               int_of_num_th] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ring_of_integers complex_ring`; `complex_ring`;
    `ring_of_int (ring_of_integers complex_ring)`; `s:num->bool`;
    `qf:num->complex`; `I:complex->complex`; `a:(num->num)->int`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; SUBSET;
                 MLDICT_RING_OF_INTEGERS_COMPLEX; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM; I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[]);;

let MLDICT_UP_PRIME_FIELD = prove
 (`!p M (sp:num->bool) (c:num->int).
        prime p /\ ~(M = 0) /\ ml_res_modular p M sp c
        ==> ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
              (integer_mod_ring p) sp (ml_theta_int (integer_mod_ring p) c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_res_modular] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:complex->complex` (X_CHOOSE_THEN `mi:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CONG")))))))) THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  ABBREV_TAC `s = {l | prime l /\ ~(l IN sp) /\ ~(l divides M)}` THEN
  SUBGOAL_THEN
   `(!l. l IN s ==> prime l /\ ~(l IN sp) /\ ~(l divides M)) /\
    (!l. prime l /\ ~(l IN sp) /\ ~(l divides M) ==> l IN s)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. l IN s ==> prime l /\ ~(l divides M)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `tp:int->bool`; `p:num`; `s:num->bool`; `c:num->int`]
   MLDICT_ANNIHILATOR_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:int^2^2->int` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ml_h1_eigen M (tp:int->bool) (integer_mod_ring p) sp
          (ml_theta_int (integer_mod_ring p) c))` THEN
    REWRITE_TAC[ml_h1_eigen; MLDICT_THETA_INT_INL] THEN
    EXISTS_TAC `v:int^2^2->int` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "KILL")))) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC MLDICT_EVAL_REDUCTION THEN
  MAP_EVERY EXISTS_TAC
   [`mi:complex->bool`; `s:num->bool`; `qcoefficient (&1)
    (f:complex->complex)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "CONG" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `f:complex->complex`]
    MLPT_EIGENFORM_PERIOD_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x0:int^2^2` STRIP_ASSUME_TAC)
     (LABEL_TAC "EIG")))) THEN
  SUBGOAL_THEN
   `(w:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 M tp (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLDICT_PARABOLIC_IN_H1 THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`; `tp:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN s
        ==> cohcarrier_hecke_t M tp l (ring_module complex_ring) w =
            SND(cohcarrier_h1 M tp (ring_module complex_ring))
               (qcoefficient (&1) f l) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "EIG" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `M:num`; `tp:int->bool`; `s:num->bool`;
    `a:(num->num)->int`; `w:int^2^2->complex`]
   MLDICT_ANNIHILATOR_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; RING_CHAR_COMPLEX_RING] THEN
    USE_THEN "KILL" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cohcarrier_h1 M tp (ring_module complex_ring))`;
    `SND(cohcarrier_h1 M tp (ring_module complex_ring))`; `s:num->bool`;
    `\l. cohcarrier_hecke_t M tp l (ring_module complex_ring)`;
    `qcoefficient (&1) (f:complex->complex)`; `w:int^2^2->complex`]
   MLLIFT_HECKEDATA_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `ring_of_int complex_ring o (a:(num->num)->int)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `complex_ring`;
    `ring_of_int complex_ring`; `I:complex->complex`;
    `qcoefficient (&1) (f:complex->complex)`; `a:(num->num)->int`]
   POLY_EXTEND_COMPOSE_COEFFS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
              MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `x0:int^2^2`) THEN
  ASM_SIMP_TAC[MLPT_H1_SMUL_APPLY; MLLIFT_H1_OPS; RESTRICTION;
               RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
               COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE]);;

let ML_AUT_DICT_UP = prove
 (`!p M (sp:num->bool) (c:num->int) (k:K ring).
     prime p /\ ~(M = 0) /\ field k /\ ring_char k = p /\
     ml_res_modular p M sp c
     ==> ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
           k sp (ml_theta_int k c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `M:num`; `sp:num->bool`; `c:num->int`]
    MLDICT_UP_PRIME_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
    `sp:num->bool`; `ml_theta_int (integer_mod_ring p) c`]
   ML_H1_EIGEN_FIELD_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FIELD_INTEGER_MOD_RING;
                    MLDICT_THETA_INT_CARRIER; DIVIDES_REFL;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLDICT_THETA_INT_COMPOSE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* The period class of a cusp form of weight 2 (the class x |-> eperiod f x  *)
(* of FLT/ml_aut_point.ml) under the module operations of H^1 and the        *)
(* operators T_l, and under polynomials in the T_l: a polynomial a with      *)
(* integer coefficients acts on the period class of f as on f through the    *)
(* Hecke algebra (the image of a in gamma0_hecke_algebra M sq).              *)
(* ========================================================================= *)

let MLDICT_EPERIOD_EQ = prove
 (`!N (u:complex->complex) v m.
        cusp_form 2 (congruence_subgroup_0 N) u /\
            (!z. z IN upper_halfplane ==> u z = v z) /\
        m IN congruence_subgroup_0 N
        ==> eperiod u m = eperiod v m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_UHP_EQ THEN
  MP_TAC(SPECL [`N:num`; `u:complex->complex`; `m:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_SIMP_TAC[]);;

let MLDICT_EPERIOD_ADD = prove
 (`!N (u:complex->complex) v m.
        cusp_form 2 (congruence_subgroup_0 N) u /\
            cusp_form 2 (congruence_subgroup_0 N) v /\
        m IN congruence_subgroup_0 N
        ==> eperiod (\z. u z + v z) m = eperiod u m + eperiod v m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:complex->complex`; `v:complex->complex`; `Cx(&1)`; `Cx(&1)`;
    `m:mat2`] EPERIOD_LINEAR) THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`N:num`; `u:complex->complex`; `m:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `v:complex->complex`; `m:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_SIMP_TAC[]);;

let MLDICT_EPERIOD_CMUL = prove
 (`!N (u:complex->complex) b m.
        cusp_form 2 (congruence_subgroup_0 N) u /\ m IN congruence_subgroup_0 N
        ==> eperiod (\z. b * u z) m = b * eperiod u m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:complex->complex`; `u:complex->complex`; `b:complex`; `Cx(&0)`;
    `m:mat2`] EPERIOD_LINEAR) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`N:num`; `u:complex->complex`; `m:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_SIMP_TAC[]);;

let MLDICT_PERIOD_CLASS_IN_H1 = prove
 (`!N (u:complex->complex).
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) u
        ==> RESTRICTION (congruence_subgroup_0 N)
             (eperiod u) IN
            group_carrier
             (FST(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module complex_ring)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDICT_PARABOLIC_IN_H1 THEN
  EXISTS_TAC `complex_ring` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE;
              COHCARRIER_GAMMA_H_TOP] THEN
  MATCH_MP_TAC MLPT_PERIOD_CLASS_PARABOLIC THEN ASM_REWRITE_TAC[]);;

let MLDICT_PERIOD_CLASS_SMUL = prove
 (`!N (u:complex->complex) b.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) u
        ==> SND(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module complex_ring)) b
              (RESTRICTION (congruence_subgroup_0 N)
                (eperiod u)) =
            RESTRICTION (congruence_subgroup_0 N)
              (eperiod (\z. b * u z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLLIFT_H1_OPS; COHCARRIER_GAMMA_H_TOP; RING_MODULE_FST_SND;
              COMPLEX_RING_CLAUSES; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLDICT_EPERIOD_CMUL THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

let MLDICT_PERIOD_CLASS_ADD = prove
 (`!N (u:complex->complex) v.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) u /\
            cusp_form 2 (congruence_subgroup_0 N) v
        ==> group_mul
              (FST(cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module complex_ring)))
              (RESTRICTION (congruence_subgroup_0 N)
                (eperiod u))
              (RESTRICTION (congruence_subgroup_0 N)
                (eperiod v)) =
            RESTRICTION (congruence_subgroup_0 N)
              (eperiod (\z. u z + v z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLLIFT_H1_OPS; COHCARRIER_GAMMA_H_TOP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLDICT_EPERIOD_ADD THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

let MLDICT_PERIOD_CLASS_HECKE = prove
 (`!N l (u:complex->complex).
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) u /\ prime l /\
            ~(l divides N)
        ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l
              (ring_module complex_ring)
              (RESTRICTION (congruence_subgroup_0 N)
                (eperiod u)) =
            RESTRICTION (congruence_subgroup_0 N)
              (eperiod (hecke l 2 u))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `congruence_subgroup_0 N` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_hecke_t; COHCARRIER_GAMMA_H_TOP;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MLPT_PERIOD_CLASS_HECKE; RESTRICTION]);;

let MLDICT_PERIOD_CLASS_POLY = prove
 (`!M (sq:num->bool) (s:num->bool) a (f:complex->complex).
        ~(M = 0) /\
        (!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        cusp_form 2 (congruence_subgroup_0 M) f
        ==> cohcarrier_heckedata_op_alg_hom complex_ring
              (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module complex_ring)) s
              (\l. cohcarrier_hecke_t M
                     (group_carrier(unit_group(integer_mod_ring M))) l
                     (ring_module complex_ring))
              (ring_of_int complex_ring o a)
              (RESTRICTION (congruence_subgroup_0 M)
                (eperiod f)) =
            RESTRICTION (congruence_subgroup_0 M) (eperiod
                (poly_extend (integer_ring,gamma0_hecke_algebra M sq)
                   (ring_of_int (gamma0_hecke_algebra M sq))
                   (\l. heckerest M (hecke l 2)) a f))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. l IN s ==> prime l /\ ~(l divides M)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ha = gamma0_hecke_algebra M sq` THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`; `tp:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN s
        ==> heckerest M (hecke l 2) IN
            ring_carrier (ha:((complex->complex)->complex->complex)ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ha" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring integer_ring s,
      (ha:((complex->complex)->complex->complex)ring))
     (poly_extend (integer_ring,ha) (ring_of_int ha)
                  (\l. heckerest M (hecke l 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (f:complex->complex).
        t IN ring_carrier (ha:((complex->complex)->complex->complex)ring) /\
        cusp_form 2 (congruence_subgroup_0 M) f
        ==> cusp_form 2 (congruence_subgroup_0 M) (t f)`
  (LABEL_TAC "CUSP") THENL
   [EXPAND_TAC "ha" THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[HECKEREST_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (f:complex->complex) z.
        cusp_form 2 (congruence_subgroup_0 M) f /\ z IN upper_halfplane
        ==> ring_of_int (ha:((complex->complex)->complex->complex)ring) n f z =
            Cx(real_of_int n) * f z`
  (LABEL_TAC "INT") THENL
   [EXPAND_TAC "ha" THEN REWRITE_TAC[gamma0_hecke_algebra] THEN
    SIMP_TAC[GAMMA0_HECKE_SUBRING_OF_INT; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
             HECKEREST_UHP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (ha:((complex->complex)->complex->complex)ring) =
    (\x y f z. x f z + y f z) /\
    ring_mul ha = (\x y f. x (y f))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ha" THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:complex->complex.
        cusp_form 2 (congruence_subgroup_0 M) f
        ==> RESTRICTION (congruence_subgroup_0 M)
             (eperiod f) IN
            group_carrier(FST(cohcarrier_h1 M tp (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:num`; `u:complex->complex`]
      MLDICT_PERIOD_CLASS_IN_H1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (u:complex->complex).
        c IN ring_carrier integer_ring /\
            cusp_form 2 (congruence_subgroup_0 M) u
        ==> SND(cohcarrier_h1 M tp (ring_module complex_ring))
               (ring_of_int complex_ring c)
               (RESTRICTION (congruence_subgroup_0 M)
                 (eperiod u)) =
            RESTRICTION (congruence_subgroup_0 M) (eperiod
                (poly_extend
                   (integer_ring,
                    (ha:((complex->complex)->complex->complex)ring))
                   (ring_of_int ha) (\l. heckerest M (hecke l 2))
                   (poly_const integer_ring c) u))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    MP_TAC(ISPECL
     [`M:num`; `u:complex->complex`; `ring_of_int complex_ring c`]
     MLDICT_PERIOD_CLASS_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MLDICT_EPERIOD_EQ THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "CUSP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT];
      ASM_SIMP_TAC[COMPLEX_RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i (u:complex->complex).
        i IN s /\ cusp_form 2 (congruence_subgroup_0 M) u
        ==> cohcarrier_hecke_t M tp i (ring_module complex_ring)
               (RESTRICTION (congruence_subgroup_0 M)
                 (eperiod u)) =
            RESTRICTION (congruence_subgroup_0 M) (eperiod
                (poly_extend
                   (integer_ring,
                    (ha:((complex->complex)->complex->complex)ring))
                   (ring_of_int ha) (\l. heckerest M (hecke l 2))
                   (poly_var integer_ring i) u))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `ha:((complex->complex)->complex->complex)ring`;
      `ring_of_int (ha:((complex->complex)->complex->complex)ring)`;
      `\l. heckerest M (hecke l 2)`; `i:num`]
     POLY_EXTEND_VAR) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`M:num`; `i:num`; `u:complex->complex`]
      MLDICT_PERIOD_CLASS_HECKE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MLDICT_EPERIOD_EQ THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "CUSP" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[HECKEREST_UHP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t1 t2 (u:complex->complex).
        t1 IN ring_carrier (ha:((complex->complex)->complex->complex)ring) /\
        t2 IN ring_carrier ha /\ cusp_form 2 (congruence_subgroup_0 M) u
        ==> group_mul (FST(cohcarrier_h1 M tp (ring_module complex_ring)))
              (RESTRICTION (congruence_subgroup_0 M)
                (eperiod (t1 u)))
              (RESTRICTION (congruence_subgroup_0 M)
                (eperiod (t2 u))) =
            RESTRICTION (congruence_subgroup_0 M)
              (eperiod (\z. t1 u z + t2 u z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `cusp_form 2 (congruence_subgroup_0 M)
        ((t1:(complex->complex)->complex->complex) u) /\
      cusp_form 2 (congruence_subgroup_0 M)
        ((t2:(complex->complex)->complex->complex) u)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "CUSP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `(t1:(complex->complex)->complex->complex) u`;
      `(t2:(complex->complex)->complex->complex) u`]
     MLDICT_PERIOD_CLASS_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `ha:((complex->complex)->complex->complex)ring`;
    `poly_extend
      (integer_ring,(ha:((complex->complex)->complex->complex)ring))
      (ring_of_int ha) (\l. heckerest M (hecke l 2))`;
    `FST(cohcarrier_h1 M tp (ring_module complex_ring))`;
    `SND(cohcarrier_h1 M tp (ring_module complex_ring))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M tp l (ring_module complex_ring)`;
    `cusp_form 2 (congruence_subgroup_0 M)`;
    `\u:complex->complex.
        RESTRICTION (congruence_subgroup_0 M)
         (eperiod u)`]
   MLDICT_HECKEDATA_INTERTWINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    USE_THEN "CUSP" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:(num->num)->int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Eichler-Shimura for the parabolic classes of the carrier: over C every    *)
(* parabolic class is the period class of a cusp form plus the conjugate of  *)
(* one (GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA, read on int^2^2).              *)
(* So a polynomial in the T_l with integer coefficients that is 0 in the     *)
(* Hecke algebra of the cusp forms kills the parabolic classes over C, and   *)
(* those over Z.                                                             *)
(* ========================================================================= *)

let MLDICT_HECKE_ALGEBRA_CUSP = prove
 (`!N (sq:num->bool) t (f:complex->complex).
        t IN ring_carrier(gamma0_hecke_algebra N sq)
        ==> cusp_form 2 (congruence_subgroup_0 N) (t f)`,
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
  MESON_TAC[HECKEREST_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]);;

let MLDICT_EPERIOD_ZERO = prove
 (`!N m. cusp_form 2 (congruence_subgroup_0 N) (\z. Cx(&0)) /\
  m IN congruence_subgroup_0 N
         ==> eperiod (\z. Cx(&0)) m = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `\z:complex. Cx(&0)`; `Cx(&0)`; `m:mat2`]
    MLDICT_EPERIOD_CMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]);;

let MLDICT_COEFF_MAP_PARABOLIC = prove
 (`!(r:R ring) (r':K ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(K->C->C)) rho y.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        y IN period_parabolic_homs (cohcarrier_gamma_h M H) mo
        ==> cohcarrier_coeff_map M H rho y IN
            period_parabolic_homs (cohcarrier_gamma_h M H) mo'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 M H (mo:B group#(R->B->B))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLDICT_PARABOLIC_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `r':K ring`; `M:num`; `H:int->bool`;
    `mo:B group#(R->B->B)`; `mo':C group#(K->C->C)`; `rho:B->C`;
    `y:int^2^2->B`] MLLIFT_COEFF_MAP_IN_H1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r':K ring`; `M:num`; `H:int->bool`; `mo':C group#(K->C->C)`]
   MLLIFT_IN_H1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:int^2^2->B) IN period_parabolic_homs (cohcarrier_gamma_h M H)
                        (mo:B group#(R->B->B))` THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; period_parabolic_hom] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int^2^2` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION; o_THM] THEN
  UNDISCH_TAC
   `group_homomorphism
     (FST(mo:B group#(R->B->B)),FST(mo':C group#(K->C->C))) (rho:B->C)` THEN
  SIMP_TAC[group_homomorphism]);;

let MLDICT_PARABOLIC_EICHLER_SHIMURA = prove
 (`!M (z:int^2^2->complex).
        ~(M = 0) /\
        z IN period_parabolic_homs (congruence_subgroup_0 M)
                                   (ring_module complex_ring)
        ==> ?f1 f2.
                cusp_form 2 (congruence_subgroup_0 M) f1 /\
                    cusp_form 2 (congruence_subgroup_0 M) f2 /\
                !x. x IN congruence_subgroup_0 M
                    ==> z x =
                        eperiod f1 x
                            +
                        cnj(eperiod f2 x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; period_parabolic_hom;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "HOM") (LABEL_TAC "PAR")))) THEN
  USE_THEN "HOM" (MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP;
           COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(LABEL_TAC "ADD") THEN
  MP_TAC(ISPECL
   [`M:num`;
    `(z:int^2^2->complex)`]
   GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2] THEN
    REWRITE_TAC[sl2z_parabolic_hom] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m1:mat2`; `m2:mat2`] THEN STRIP_TAC THEN
      REWRITE_TAC[MAT2_MUL_RING_MAT2] THEN
      USE_THEN "ADD" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `m:mat2` THEN REWRITE_TAC[sl2z_parabolic] THEN STRIP_TAC THEN
      USE_THEN "PAR" MATCH_MP_TAC THEN
      SUBST1_TAC(ISPEC `m:int^2^2` RING_MAT2_EXPAND) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_INTEGER_MAT2] THEN
      ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f2:complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ES"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "ES" (MP_TAC o
    SPEC `(x:int^2^2)`) THEN
  ASM_REWRITE_TAC[MAT2_MUL_RING_MAT2]);;

let MLDICT_PARABOLIC_PERIOD_DECOMPOSITION = prove
 (`!M (z:int^2^2->complex).
        ~(M = 0) /\
        z IN period_parabolic_homs
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M))))
              (ring_module complex_ring)
        ==> ?f1 f2.
                cusp_form 2 (congruence_subgroup_0 M) f1 /\
                    cusp_form 2 (congruence_subgroup_0 M) f2 /\
                z = group_mul
                     (FST(cohcarrier_h1 M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module complex_ring)))
                     (RESTRICTION (congruence_subgroup_0 M)
                       (eperiod f1))
                     (cohcarrier_coeff_map M
                       (group_carrier(unit_group(integer_mod_ring M))) cnj
                       (RESTRICTION (congruence_subgroup_0 M)
                         (eperiod f2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `z:int^2^2->complex`]
    MLDICT_PARABOLIC_EICHLER_SHIMURA) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f2:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `congruence_subgroup_0 M` THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `(z:int^2^2->complex) IN
      period_parabolic_homs (congruence_subgroup_0 M)
                            (ring_module complex_ring)` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[MLLIFT_H1_OPS; COHCARRIER_GAMMA_H_TOP;
                RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MLLIFT_H1_OPS; COHCARRIER_GAMMA_H_TOP; RESTRICTION;
                 cohcarrier_coeff_map; o_THM; RING_MODULE_FST_SND;
                 RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES]]);;

let MLDICT_PERIOD_CLASS_KILLED = prove
 (`!M (sq:num->bool) (s:num->bool) a (f:complex->complex).
        ~(M = 0) /\
        (!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,gamma0_hecke_algebra M sq)
          (ring_of_int (gamma0_hecke_algebra M sq))
          (\l. heckerest M (hecke l 2)) a =
        ring_0(gamma0_hecke_algebra M sq) /\
        cusp_form 2 (congruence_subgroup_0 M) f
        ==> cohcarrier_heckedata_op_alg_hom complex_ring
              (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module complex_ring)) s
              (\l. cohcarrier_hecke_t M
                     (group_carrier(unit_group(integer_mod_ring M))) l
                     (ring_module complex_ring))
              (ring_of_int complex_ring o a)
              (RESTRICTION (congruence_subgroup_0 M)
                (eperiod f)) =
            group_id
             (FST(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module complex_ring)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `s:num->bool`; `a:(num->num)->int`;
    `f:complex->complex`] MLDICT_PERIOD_CLASS_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; MLLIFT_H1_OPS;
              COHCARRIER_GAMMA_H_TOP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC MLDICT_EPERIOD_ZERO THEN EXISTS_TAC `M:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `ring_0(gamma0_hecke_algebra M sq)`;
    `f:complex->complex`] MLDICT_HECKE_ALGEBRA_CUSP) THEN
  REWRITE_TAC[RING_0] THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]);;

let MLDICT_HECKE_POLY_PARABOLIC_COMPLEX = prove
 (`!M (sq:num->bool) (s:num->bool) a z.
        ~(M = 0) /\
        (!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,gamma0_hecke_algebra M sq)
          (ring_of_int (gamma0_hecke_algebra M sq))
          (\l. heckerest M (hecke l 2)) a =
        ring_0(gamma0_hecke_algebra M sq) /\
        z IN period_parabolic_homs
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M))))
              (ring_module complex_ring)
        ==> cohcarrier_heckedata_op_alg_hom complex_ring
              (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module complex_ring)) s
              (\l. cohcarrier_hecke_t M
                     (group_carrier(unit_group(integer_mod_ring M))) l
                     (ring_module complex_ring))
              (ring_of_int complex_ring o a) z =
            group_id
             (FST(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module complex_ring)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ZERO") ASSUME_TAC) THEN
  MP_TAC(SPECL [`M:num`; `z:int^2^2->complex`]
    MLDICT_PARABOLIC_PERIOD_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC)))) THEN
  ABBREV_TAC
   `u1 = RESTRICTION (congruence_subgroup_0 M)
          (eperiod f1)`
          THEN
  ABBREV_TAC
   `u2 = RESTRICTION (congruence_subgroup_0 M)
          (eperiod f2)`
          THEN
  SUBGOAL_THEN `!l. l IN s ==> prime l /\ ~(l divides M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module complex_ring),FST(ring_module complex_ring)) cnj`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int complex_ring o (a:(num->num)->int) IN
    ring_carrier(poly_ring complex_ring s) /\
    cnj o (ring_of_int complex_ring o (a:(num->num)->int)) =
    ring_of_int complex_ring o a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `integer_ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_RING_OF_INT; CNJ_CX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `s:num->bool`] MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `f1:complex->complex`]
    MLDICT_PERIOD_CLASS_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `f2:complex->complex`]
    MLDICT_PERIOD_CLASS_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `s:num->bool`; `a:(num->num)->int`;
    `f1:complex->complex`] MLDICT_PERIOD_CLASS_KILLED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `s:num->bool`; `a:(num->num)->int`;
    `f2:complex->complex`] MLDICT_PERIOD_CLASS_KILLED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module complex_ring`; `ring_module complex_ring`; `cnj`;
    `u2:int^2^2->complex`] MLLIFT_COEFF_MAP_IN_H1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module complex_ring`; `ring_module complex_ring`; `cnj`]
   MLLIFT_COEFF_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `cnj`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `s:num->bool`;
    `ring_of_int complex_ring o (a:(num->num)->int)`;
    `u2:int^2^2->complex`] MLDICT_REDUCTION) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; RING_HOMOMORPHISM_CNJ] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module complex_ring))`;
    `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module complex_ring))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M
           (group_carrier(unit_group(integer_mod_ring M))) l
           (ring_module complex_ring)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `ring_of_int complex_ring o (a:(num->num)->int)` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`u1:int^2^2->complex`;
    `cohcarrier_coeff_map M (group_carrier(unit_group(integer_mod_ring M)))
       cnj (u2:int^2^2->complex)`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let MLDICT_HECKE_POLY_PARABOLIC = prove
 (`!M (sq:num->bool) (s:num->bool) a y.
        ~(M = 0) /\
        (!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,gamma0_hecke_algebra M sq)
          (ring_of_int (gamma0_hecke_algebra M sq))
          (\l. heckerest M (hecke l 2)) a =
        ring_0(gamma0_hecke_algebra M sq) /\
        y IN period_parabolic_homs
              (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M))))
              (ring_module integer_ring)
        ==> cohcarrier_heckedata_op_alg_hom integer_ring
              (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                 (ring_module integer_ring)) s
              (\l. cohcarrier_hecke_t M
                     (group_carrier(unit_group(integer_mod_ring M))) l
                     (ring_module integer_ring)) a y =
            group_id
             (FST(cohcarrier_h1 M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module integer_ring)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ZERO") ASSUME_TAC) THEN
  SUBGOAL_THEN `!l. l IN s ==> prime l /\ ~(l divides M)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module integer_ring),FST(ring_module complex_ring))
     (ring_of_int complex_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module integer_ring`; `y:int^2^2->int`]
   MLDICT_PARABOLIC_IN_H1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module integer_ring`; `ring_module complex_ring`;
    `ring_of_int complex_ring`; `y:int^2^2->int`]
   MLDICT_COEFF_MAP_PARABOLIC) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module integer_ring`; `ring_module complex_ring`;
    `ring_of_int complex_ring`] MLLIFT_COEFF_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `s:num->bool`] MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module integer_ring))`;
    `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (ring_module integer_ring))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M
           (group_carrier(unit_group(integer_mod_ring M))) l
           (ring_module integer_ring)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:(num->num)->int` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int^2^2->int` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `s:num->bool`; `a:(num->num)->int`;
    `cohcarrier_coeff_map M (group_carrier(unit_group(integer_mod_ring M)))
       (ring_of_int complex_ring) (y:int^2^2->int)`]
   MLDICT_HECKE_POLY_PARABOLIC_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `s:num->bool`;
    `a:(num->num)->int`; `y:int^2^2->int`] MLDICT_REDUCTION) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF;
                  RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module integer_ring`; `ring_of_int complex_ring`;
    `cohcarrier_heckedata_op_alg_hom integer_ring
      (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
         (ring_module integer_ring)) s
      (\l. cohcarrier_hecke_t M
             (group_carrier(unit_group(integer_mod_ring M))) l
             (ring_module integer_ring)) a (y:int^2^2->int)`;
    `group_id
      (FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module integer_ring)))`]
   MLLIFT_COEFF_MAP_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE; GROUP_ID;
                  RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[RING_OF_INT_EQ_CHAR_0; RING_CHAR_COMPLEX_RING]);;

(* ========================================================================= *)
(* ML_AUT_DICT_DOWN. Let x be a nonzero class of H^1(Gamma_0(M), F_p) with   *)
(* T_l x = c l x for the primes l in s, and l1 in s with l1 = 1 mod M and    *)
(* c l1 <> l1 + 1 mod p. Then x is the reduction of a class y over Z (by     *)
(* ML_AUT_LIFT), y' = T_l1 y - (l1 + 1) y is parabolic, and a polynomial a   *)
(* in the T_l that is 0 in the Hecke algebra kills y'; reduced modulo p      *)
(* this gives a(c) (c l1 - (l1 + 1)) x = 0, so a(c) = 0 mod p: the kernel    *)
(* of Z[X] -> Hecke algebra lies in the kernel of Z[X] -> F_p.               *)
(* ========================================================================= *)

let MLDICT_KERNEL_INCLUSION = prove
 (`!M p (sq:num->bool) (s:num->bool) (c:num->int) x l1 a.
        ~(M = 0) /\ prime p /\
        (!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
        x IN group_carrier
              (FST(cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module(integer_mod_ring p)))) /\
        ~(x = group_id
               (FST(cohcarrier_h1 M
                     (group_carrier(unit_group(integer_mod_ring M)))
                     (ring_module(integer_mod_ring p))))) /\
        (!l. l IN s
             ==> cohcarrier_hecke_t M
                   (group_carrier(unit_group(integer_mod_ring M))) l
                   (ring_module(integer_mod_ring p)) x =
                 SND(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module(integer_mod_ring p)))
                    (ring_of_int (integer_mod_ring p) (c l)) x) /\
        l1 IN s /\ (l1 == 1) (mod M) /\
        ~(ring_of_int (integer_mod_ring p) (c l1) =
          ring_of_num (integer_mod_ring p) (l1 + 1)) /\
        a IN ring_carrier(poly_ring integer_ring s) /\
        poly_extend (integer_ring,gamma0_hecke_algebra M sq)
          (ring_of_int (gamma0_hecke_algebra M sq))
          (\l. heckerest M (hecke l 2)) a =
        ring_0(gamma0_hecke_algebra M sq)
        ==> poly_extend (integer_ring,integer_mod_ring p)
              (ring_of_int (integer_mod_ring p))
              (\l. ring_of_int (integer_mod_ring p) (c l)) a =
            ring_0(integer_mod_ring p)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "EIG") MP_TAC) THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "ZERO") THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. l IN s ==> prime l /\ ~(l divides M)) /\
    prime l1 /\ ~(l1 divides M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (integer_mod_ring p) /\
    ring_homomorphism (integer_ring,integer_mod_ring p)
                      (ring_of_int (integer_mod_ring p)) /\
    IMAGE (ring_of_int (integer_mod_ring p)) (ring_carrier integer_ring) =
    ring_carrier(integer_mod_ring p)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;
                    RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    MP_TAC(SPEC `p:num` RING_EPIMORPHISM_INTEGER_MOD_RING) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring integer_ring s,integer_mod_ring p)
     (poly_extend (integer_ring,integer_mod_ring p)
        (ring_of_int (integer_mod_ring p))
        (\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)))`
  (LABEL_TAC "TH") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `l1:num`; `integer_ring`; `integer_mod_ring p`;
    `ring_of_int (integer_mod_ring p)`; `x:int^2^2->int`;
    `ring_of_int (integer_mod_ring p) ((c:num->int) l1)`] ML_AUT_LIFT) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  ANTS_TAC THENL
   [USE_THEN "EIG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `M:num`; `tp:int->bool`; `s:num->bool`]
    MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `M:num`; `tp:int->bool`; `s:num->bool`]
   MLDICT_HECKE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `FST(cohcarrier_h1 M tp (ring_module integer_ring))`;
    `SND(cohcarrier_h1 M tp (ring_module integer_ring))`; `s:num->bool`;
    `\l. cohcarrier_hecke_t M tp l (ring_module integer_ring)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "OPS")
   (CONJUNCTS_THEN2 (LABEL_TAC "VAR") (LABEL_TAC "CONST")))) THEN
  SUBGOAL_THEN
   `?b. b IN ring_carrier(poly_ring integer_ring s) /\
        cohcarrier_heckedata_op_alg_hom integer_ring
          (cohcarrier_h1 M tp (ring_module integer_ring)) s
          (\l. cohcarrier_hecke_t M tp l (ring_module integer_ring)) b y =
        group_div (FST(cohcarrier_h1 M tp (ring_module integer_ring)))
          (cohcarrier_hecke_t M tp l1 (ring_module integer_ring) y)
          (SND(cohcarrier_h1 M tp (ring_module integer_ring))
             (ring_of_num integer_ring (l1 + 1)) y) /\
        ~(poly_extend (integer_ring,integer_mod_ring p)
            (ring_of_int (integer_mod_ring p))
            (\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)) b =
          ring_0(integer_mod_ring p))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_sub (poly_ring integer_ring s) (poly_var integer_ring l1)
        (poly_const integer_ring (ring_of_num integer_ring (l1 + 1)))` THEN
    SUBGOAL_THEN
     `poly_var integer_ring l1 IN ring_carrier(poly_ring integer_ring s) /\
      poly_const integer_ring (ring_of_num integer_ring (l1 + 1)) IN
      ring_carrier(poly_ring integer_ring s)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB];
      REWRITE_TAC[ring_sub; group_div] THEN
      USE_THEN "OPS" (MP_TAC o SPECL
       [`poly_var integer_ring l1:(num->num)->int`;
        `ring_neg (poly_ring integer_ring (s:num->bool))
           (poly_const integer_ring (ring_of_num integer_ring (l1 + 1)))`;
        `y:int^2^2->int`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_NEG];
        DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2)] THEN
      USE_THEN "OPS" (MP_TAC o SPECL
       [`poly_const integer_ring (ring_of_num integer_ring (l1 + 1)):
         (num->num)->int`;
        `poly_const integer_ring (ring_of_num integer_ring (l1 + 1)):
         (num->num)->int`;
        `y:int^2^2->int`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)] THEN
      USE_THEN "VAR" (MP_TAC o SPECL [`l1:num`; `y:int^2^2->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "CONST" (MP_TAC o SPECL
       [`ring_of_num integer_ring (l1 + 1)`; `y:int^2^2->int`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      USE_THEN "TH" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST; RING_OF_NUM;
                   RING_OF_INT; RING_SUB_EQ_0] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ISPEC `integer_mod_ring p` RING_HOMOMORPHISM_INTEGER_RING_OF_INT)] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `M:num`; `l1:num`; `ring_additive_group integer_ring`;
    `ring_mul integer_ring`; `y:int^2^2->int`]
   COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_TOP) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `((l1:num) == 1) (mod M)` THEN
    UNDISCH_TAC `((t:num) * t) divides M` THEN CONV_TAC NUMBER_RULE;
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `sq:num->bool`; `s:num->bool`; `a:(num->num)->int`;
    `group_div (FST(cohcarrier_h1 M tp (ring_module integer_ring)))
       (cohcarrier_hecke_t M tp l1 (ring_module integer_ring) y)
       (SND(cohcarrier_h1 M tp (ring_module integer_ring))
          (ring_of_num integer_ring (l1 + 1)) (y:int^2^2->int))`]
   MLDICT_HECKE_POLY_PARABOLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "OPS" (MP_TAC o SPECL
   [`a:(num->num)->int`; `b:(num->num)->int`; `y:int^2^2->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `tp:int->bool`; `ring_module integer_ring`;
    `ring_module (integer_mod_ring p)`; `ring_of_int (integer_mod_ring p)`]
   MLLIFT_COEFF_MAP_ID) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring p`; `ring_of_int (integer_mod_ring p)`;
    `M:num`; `tp:int->bool`; `s:num->bool`;
    `ring_mul (poly_ring integer_ring s) a (b:(num->num)->int)`;
    `y:int^2^2->int`] MLDICT_REDUCTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `FST(cohcarrier_h1 M tp (ring_module(integer_mod_ring p)))`;
    `SND(cohcarrier_h1 M tp (ring_module(integer_mod_ring p)))`;
    `s:num->bool`;
    `\l. cohcarrier_hecke_t M tp l (ring_module(integer_mod_ring p))`;
    `\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)`;
    `x:int^2^2->int`] MLLIFT_HECKEDATA_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN USE_THEN "EIG" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_of_int (integer_mod_ring p) o
    ring_mul (poly_ring integer_ring s) a (b:(num->num)->int)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `integer_ring` THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring p`; `integer_mod_ring p`;
    `ring_of_int (integer_mod_ring p)`; `I:int->int`;
    `\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)`;
    `ring_mul (poly_ring integer_ring s) a (b:(num->num)->int)`]
   POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "TH" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `M:num`; `tp:int->bool`;
    `ring_module (integer_mod_ring p)`; `x:int^2^2->int`]
   MLLIFT_H1_NONZERO_VALUE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:int^2^2->int) z0 IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_mod_ring p`; `M:num`; `tp:int->bool`;
      `ring_module (integer_mod_ring p)`; `x:int^2^2->int`; `z0:int^2^2`]
     MLLIFT_H1_VALUES) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `z0:int^2^2`) THEN
  ASM_SIMP_TAC[MLPT_H1_SMUL_APPLY; MLLIFT_H1_OPS; RESTRICTION;
               RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_MUL; POLY_EXTEND]);;

(* ========================================================================= *)
(* The Hecke algebra gamma0_hecke_algebra M sq, sq containing the primes of  *)
(* M, is a quotient of the polynomial ring over Z on the primes outside sq   *)
(* not dividing M (X_l |-> T_l); and a maximal ideal of it with p and the    *)
(* T_l - c l gives residual modularity (GAMMA0_HECKE_ALGEBRA_                *)
(* MAXIMAL_IDEAL_INTEGRAL_EIGENFORM; for a curve: FLT/ecresmodhecke.ml).     *)
(* ========================================================================= *)

let MLDICT_HECKE_ALGEBRA_EPIMORPHISM = prove
 (`!M (sq:num->bool).
        (!q. prime q /\ q divides M ==> q IN sq)
        ==> ring_epimorphism
             (poly_ring integer_ring
                {l | prime l /\ ~(l divides M) /\ ~(l IN sq)},
              gamma0_hecke_algebra M sq)
             (poly_extend (integer_ring,gamma0_hecke_algebra M sq)
                (ring_of_int (gamma0_hecke_algebra M sq))
                (\l. heckerest M (hecke l 2)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {l | prime l /\ ~(l divides M) /\ ~(l IN sq)}` THEN
  ABBREV_TAC `ha = gamma0_hecke_algebra M sq` THEN
  SUBGOAL_THEN `!l. l IN s <=> prime l /\ ~(l divides M) /\ ~(l IN sq)`
  (LABEL_TAC "S") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN sq)
        ==> heckerest M (hecke l 2) IN
            ring_carrier (ha:((complex->complex)->complex->complex)ring)`
  (LABEL_TAC "TIN") THENL
   [EXPAND_TAC "ha" THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_T]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier (ha:((complex->complex)->complex->complex)ring) <=>
        ?s0. gamma0_hecke_algebra_ops M sq s0 /\ t = heckerest M s0`
  (LABEL_TAC "CAR") THENL
   [EXPAND_TAC "ha" THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring integer_ring s,
      (ha:((complex->complex)->complex->complex)ring))
     (poly_extend (integer_ring,ha) (ring_of_int ha)
                  (\l. heckerest M (hecke l 2)))`
  (LABEL_TAC "EPS") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    X_GEN_TAC `l:num` THEN USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "TIN" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
   [USE_THEN "EPS" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "EPS" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s0. gamma0_hecke_algebra_ops M sq s0
         ==> gamma0_hecke_algebra_ops M sq s0 /\
             ?a. a IN ring_carrier(poly_ring integer_ring s) /\
                 poly_extend
                  (integer_ring,
                   (ha:((complex->complex)->complex->complex)ring))
                  (ring_of_int ha) (\l. heckerest M (hecke l 2)) a =
                 heckerest M s0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC gamma0_hecke_algebra_ops_INDUCT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[gamma0_hecke_algebra_ops_RULES];
      EXISTS_TAC `ring_1 (poly_ring integer_ring (s:num->bool))` THEN
      REWRITE_TAC[RING_1] THEN
      USE_THEN "EPS" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      EXPAND_TAC "ha" THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
      EXISTS_TAC `poly_var integer_ring l:(num->num)->int` THEN
      CONJ_TAC THENL
       [USE_THEN "S" (fun th -> ASM_REWRITE_TAC[POLY_VAR; th]);
        MP_TAC(ISPECL
         [`integer_ring`; `ha:((complex->complex)->complex->complex)ring`;
          `ring_of_int (ha:((complex->complex)->complex->complex)ring)`;
          `\l. heckerest M (hecke l 2)`; `l:num`] POLY_EXTEND_VAR) THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]];
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a1:(num->num)->int` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a2:(num->num)->int` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
      EXISTS_TAC
       `ring_sub (poly_ring integer_ring s) a1 (a2:(num->num)->int)` THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      USE_THEN "EPS" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      EXPAND_TAC "ha" THEN
      REWRITE_TAC[ring_sub; GAMMA0_HECKE_ALGEBRA_CLAUSES; GSYM complex_sub;
                  HECKEREST_SUB];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a1:(num->num)->int` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a2:(num->num)->int` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
      EXISTS_TAC
       `ring_mul (poly_ring integer_ring s) a1 (a2:(num->num)->int)` THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      USE_THEN "EPS" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      EXPAND_TAC "ha" THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
      MATCH_MP_TAC HECKEREST_COMPOSE THEN
      ASM_SMT_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN
  USE_THEN "CAR" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[]);;

let MLDICT_RES_MODULAR_OF_MAXIMAL_IDEAL = prove
 (`!p M (sq:num->bool) (c:num->int) m.
        ~(M = 0) /\
        maximal_ideal (gamma0_hecke_algebra M sq) m /\
        ring_of_num (gamma0_hecke_algebra M sq) p IN m /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN sq)
             ==> ring_sub (gamma0_hecke_algebra M sq)
                   (heckerest M (hecke l 2))
                   (ring_of_int (gamma0_hecke_algebra M sq) (c l)) IN m)
        ==> ml_res_modular p M sq c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN sq)
        ==> heckerest M (hecke l 2) IN
            ring_carrier(gamma0_hecke_algebra M sq)`
  (LABEL_TAC "tin") THENL
   [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_T]; ALL_TAC] THEN
  REWRITE_TAC[ml_res_modular] THEN
  MP_TAC(ISPECL [`M:num`; `sq:num->bool`;
                 `m:((complex->complex)->complex->complex)->bool`]
    GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))))) THEN
  MP_TAC(ISPECL [`M:num`; `sq:num->bool`; `f:complex->complex`]
    GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:((complex->complex)->complex->complex)->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eig")
       (CONJUNCTS_THEN2 (LABEL_TAC "tl") (K ALL_TAC))))) THEN
  SUBGOAL_THEN `?z0:complex. z0 IN upper_halfplane /\
      ~((f:complex->complex) z0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `2`; `f:complex->complex`]
      GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(gamma0_hecke_algebra M sq)
        ==> (ev:((complex->complex)->complex->complex)->complex) t IN
            ring_carrier(ring_of_integers complex_ring) /\
            (t IN m ==> ev t IN mi)`
  (LABEL_TAC "Q") THENL
   [X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    USE_THEN "P" (fun th -> X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC
     (MP (SPEC `t:(complex->complex)->complex->complex` th) (ASSUME
       `t IN ring_carrier(gamma0_hecke_algebra M sq)`))) THEN
    SUBGOAL_THEN
     `(ev:((complex->complex)->complex->complex)->complex) t = a`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`(ev:((complex->complex)->complex->complex)->complex) t`;
      `a:complex`; `(f:complex->complex) z0`] COMPLEX_EQ_MUL_RCANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `mi:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(ev:((complex->complex)->complex->complex)->complex)
        (ring_of_num (gamma0_hecke_algebra M sq) p) = Cx(&p)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`gamma0_hecke_algebra M sq`; `complex_ring`;
        `ev:((complex->complex)->complex->complex)->complex`]
       RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `complex_ring = complex_ring` SUBST1_TAC THENL
       [REWRITE_TAC[complex_ring; complex_ring];
        REWRITE_TAC[COMPLEX_RING_OF_NUM]];
      ALL_TAC] THEN
    USE_THEN "Q"
     (MP_TAC o SPEC `ring_of_num (gamma0_hecke_algebra M sq) p`) THEN
    REWRITE_TAC[RING_OF_NUM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  USE_THEN "tin" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(ev:((complex->complex)->complex->complex)->complex)
      (heckerest M (hecke l 2)) = qcoefficient (&1) f l`
  (SUBST1_TAC o SYM) THENL
   [USE_THEN "tl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (gamma0_hecke_algebra M sq) (heckerest M (hecke l 2))
      (ring_of_int (gamma0_hecke_algebra M sq) (c l)) IN
    ring_carrier(gamma0_hecke_algebra M sq)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ring_of_integers complex_ring) =
    ring_sub complex_ring /\
    Cx(real_of_int(c l)) =
    ring_of_int complex_ring ((c:num->int) l)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ring_of_integers; RING_SUB_SUBRING_GENERATED;
                COMPLEX_NUMBER_RING_OF_INT] THEN
    REWRITE_TAC[complex_ring; complex_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub complex_ring
      ((ev:((complex->complex)->complex->complex)->complex)
         (heckerest M (hecke l 2)))
      (ring_of_int complex_ring (c l)) =
    ev (ring_sub (gamma0_hecke_algebra M sq) (heckerest M (hecke l 2))
          (ring_of_int (gamma0_hecke_algebra M sq) ((c:num->int) l)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`gamma0_hecke_algebra M sq`; `complex_ring`;
      `ev:((complex->complex)->complex->complex)->complex`]
     RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL
     [`gamma0_hecke_algebra M sq`; `complex_ring`;
      `ev:((complex->complex)->complex->complex)->complex`]
     RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The direction from H^1 to forms over the prime field, for a set sq of     *)
(* primes that contains the prime divisors of M: an eigenvector x over F_p   *)
(* of the T_l outside sq with the values c l, and one prime l1 = 1 mod M     *)
(* outside sq with c l1 <> l1 + 1 mod p. The kernel of the evaluation of     *)
(* Z[X_l] in the Hecke algebra lies in the kernel of X_l |-> c l mod p, so   *)
(* the image of the latter kernel is a maximal ideal of the Hecke algebra.   *)
(* ------------------------------------------------------------------------- *)

let MLDICT_DOWN_CORE = prove
 (`!p M (sq:num->bool) (c:num->int) x l1.
        prime p /\ ~(M = 0) /\
        (!q. prime q /\ q divides M ==> q IN sq) /\
        x IN group_carrier
              (FST(cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module(integer_mod_ring p)))) /\
        ~(x = group_id
               (FST(cohcarrier_h1 M
                     (group_carrier(unit_group(integer_mod_ring M)))
                     (ring_module(integer_mod_ring p))))) /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN sq)
             ==> cohcarrier_hecke_t M
                   (group_carrier(unit_group(integer_mod_ring M))) l
                   (ring_module(integer_mod_ring p)) x =
                 SND(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module(integer_mod_ring p)))
                    (ring_of_int (integer_mod_ring p) (c l)) x) /\
        prime l1 /\ ~(l1 IN sq) /\ (l1 == 1) (mod M) /\
        ~(ring_of_int (integer_mod_ring p) (c l1) =
          ring_of_num (integer_mod_ring p) (l1 + 1))
        ==> ml_res_modular p M sq c`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "EIG") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `s = {l | prime l /\ ~(l divides M) /\ ~(l IN sq)}` THEN
  SUBGOAL_THEN
   `(!l. l IN s ==> prime l /\ ~(l divides M) /\ ~(l IN sq)) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN sq) ==> l IN s)`
  (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "S2")) THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `~((l1:num) divides M)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLLIFT_NOT_DIVIDES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(l1:num) IN s` ASSUME_TAC THENL
   [USE_THEN "S2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `field (integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra M sq`; `s:num->bool`;
    `\l. heckerest M (hecke l 2)`] MLDICT_POLY_EXTEND_VAR_SUB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
    USE_THEN "S1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "EN") (LABEL_TAC "EV"))) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `s:num->bool`;
    `\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)`]
   MLDICT_POLY_EXTEND_VAR_SUB) THEN
  REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TH")
   (CONJUNCTS_THEN2 (LABEL_TAC "TN") (LABEL_TAC "TV"))) THEN
  SUBGOAL_THEN
   `ring_epimorphism (poly_ring integer_ring s,integer_mod_ring p)
     (poly_extend (integer_ring,integer_mod_ring p)
        (ring_of_int (integer_mod_ring p))
        (\l. ring_of_int (integer_mod_ring p) ((c:num->int) l)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
     [USE_THEN "TH" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "TH" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN
    MP_TAC(SPEC `y:int` (GEN_REWRITE_RULE I [EXTENSION]
     (CONJUNCT2(REWRITE_RULE[ring_epimorphism]
        (SPEC `p:num` RING_EPIMORPHISM_INTEGER_MOD_RING))))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `poly_const integer_ring n:(num->num)->int` THEN
    ASM_REWRITE_TAC[POLY_CONST] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC POLY_EXTEND_CONST THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring integer_ring (s:num->bool)`; `gamma0_hecke_algebra M sq`;
    `integer_mod_ring p`;
    `poly_extend (integer_ring,gamma0_hecke_algebra M sq)
       (ring_of_int (gamma0_hecke_algebra M sq))
       (\l. heckerest M (hecke l 2))`;
    `poly_extend (integer_ring,integer_mod_ring p)
       (ring_of_int (integer_mod_ring p))
       (\l. ring_of_int (integer_mod_ring p) ((c:num->int) l))`]
   MLDICT_MAXIMAL_IDEAL_KERNEL_INCLUSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `sq:num->bool`]
        MLDICT_HECKE_ALGEBRA_EPIMORPHISM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:(num->num)->int` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `p:num`; `sq:num->bool`; `s:num->bool`; `c:num->int`;
      `x:int^2^2->int`; `l1:num`; `a:(num->num)->int`]
     MLDICT_KERNEL_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "EIG" MATCH_MP_TAC THEN USE_THEN "S1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m:((complex->complex)->complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IM"))) THEN
  MATCH_MP_TAC MLDICT_RES_MODULAR_OF_MAXIMAL_IDEAL THEN
  EXISTS_TAC `m:((complex->complex)->complex->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "EN" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "IM" MATCH_MP_TAC THEN
    USE_THEN "TN" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR; DIVIDES_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(l:num) IN s` ASSUME_TAC THENL
   [USE_THEN "S2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "EV" (MP_TAC o SPECL [`l:num`; `(c:num->int) l`]) THEN
  REMOVE_THEN "TV" (MP_TAC o SPECL [`l:num`; `(c:num->int) l`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  USE_THEN "IM" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_OF_INT]);;

let MLDICT_DOWN_PRIME_FIELD = prove
 (`!p M (sp:num->bool) (c:num->int).
        prime p /\ ~(M = 0) /\
        ml_non_eisenstein (integer_mod_ring p) sp
          (ml_theta_int (integer_mod_ring p) c) /\
        ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
          (integer_mod_ring p) sp (ml_theta_int (integer_mod_ring p) c)
        ==> ml_res_modular p M sp c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_h1_eigen; ml_non_eisenstein; MLDICT_THETA_INT_INL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o SPEC `M:num`)
     (X_CHOOSE_THEN `x:int^2^2->int`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EIG"))))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((l1:num) divides M)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLLIFT_NOT_DIVIDES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `M:num`; `{l:num | l IN sp \/ l divides M}`; `c:num->int`;
    `x:int^2^2->int`; `l1:num`] MLDICT_DOWN_CORE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "EIG" MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ml_res_modular] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `mi:complex->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CG")))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  USE_THEN "CG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ========================================================================= *)
(* ML_AUT_DICT_DOWN: from an eigenvector over a field k of characteristic p  *)
(* to a form (descent to the prime field, then MLDICT_DOWN_PRIME_FIELD).     *)
(* ========================================================================= *)

let ML_AUT_DICT_DOWN = prove
 (`!p M (sp:num->bool) (c:num->int) (k:K ring).
     prime p /\ ~(M = 0) /\ field k /\ ring_char k = p /\
     ml_non_eisenstein k sp (ml_theta_int k c) /\
     ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M)))
       k sp (ml_theta_int k c)
     ==> ml_res_modular p M sp c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MLDICT_DOWN_PRIME_FIELD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ml_non_eisenstein (k:K ring) sp (ml_theta_int k c)` THEN
    REWRITE_TAC[ml_non_eisenstein; MLDICT_THETA_INT_INL;
                GSYM RING_OF_INT_OF_NUM; RING_OF_INT_EQ] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
    `sp:num->bool`; `ml_theta_int (integer_mod_ring p) c`]
   ML_H1_EIGEN_FIELD_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FIELD_INTEGER_MOD_RING;
                    MLDICT_THETA_INT_CARRIER; DIVIDES_REFL;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLDICT_THETA_INT_COMPOSE] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th]));;

(* ========================================================================= *)
(* ML_AUT_DICT_EC: for a curve with irreducible mod p representation the     *)
(* residual modularity of level M is the existence of an eigenvector of      *)
(* H^1(Gamma_0(M), F_p) for the system a_l of the curve.                     *)
(* ========================================================================= *)

let MLDICT_FINITE_BAD_PRIMES = prove
 (`!w p. ~(ec_disc(integer_ring,w) = &0)
         ==> FINITE {l | ~ec_good_prime_for w l \/ l = p}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`; `p:num`] THEN
  DISCH_TAC THEN REWRITE_TAC[ec_good_prime_for] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(p:num) INSERT
    {l:num | (&l:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; MLDICT_FINITE_INT_DIVISORS] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[]);;

the_interface := ml_aut_dict_saved_interface;;
type_invention_error := ml_aut_dict_saved_tie;;
