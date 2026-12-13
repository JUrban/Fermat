(* ========================================================================= *)
(* Modularity lifting, at q: THE DIAMONDS AT THE TAYLOR-WILES PRIMES         *)
(* LIE IN THE TRACE ALGEBRA OF THE CHARACTER QUOTIENT.                       *)
(*                                                                           *)
(* The data are those of FLT/ml_aut_repchi_ring.ml: a level N, a set Tp      *)
(* of primes dividing N exactly once, a Taylor-Wiles set Q with roots al,    *)
(* L = cohcarrier_tw_level N Q, the group H = cohcarrier_tw_units p L        *)
(* (Tp UNION Q). For a character psi of the diamonds at Tp let MP be the     *)
(* quotient cohcarrier_tw_char_quotient .. psi of the Taylor-Wiles module,   *)
(* TP = cohcarrier_tw_char_hecke_ring .. psi its Hecke ring, and pho t the   *)
(* operator of a generator t on MP (U_q at INL q, the diamond of the class   *)
(* d at INR d). Let asub be a subring of TP that is, with the same residue   *)
(* map pP as TP, a complete noetherian local ring, and rhoA an adic          *)
(* representation of the absolute Galois group of the rationals over asub    *)
(* that reduces to rb and satisfies in TP the relation of Frobenius and      *)
(* inertia at the primes of Q:                                               *)
(*                                                                           *)
(*   REL2  for q in Q, an inertia element sg at q that raises the q-th roots *)
(*         of unity to the power u, u = 1 modulo L DIV q, a Frobenius        *)
(*         element fq at q that raises them to the power w, w = q modulo     *)
(*         L DIV q, and classes d, e with d d [u] and e e [w] in H:          *)
(*           (rhoA fq - <e> U_q) (rhoA sg - <d [u]>) = 0.                    *)
(*                                                                           *)
(*   ML_IAX_DIAM    then the operator of every diamond at Q (a unit class d  *)
(*                  modulo L with d = 1 modulo N) lies in asub.              *)
(*   MLXE_DIAM_CORE the same with the three facts on TP that the proof uses  *)
(*                  as antecedents: the operators lie in TP, the diamonds    *)
(*                  multiply as the classes, and those of H are 1. They are  *)
(*                  conjuncts of ML_IAX_TPRING (FLT/ml_q_psitrace.ml),       *)
(*                  from which ML_IAX_DIAM follows.                          *)
(*                                                                           *)
(* How the proof goes. The reduction of rhoA fq has the two different        *)
(* eigenvalues al q and y (tw_set, ia_tw_alpha, ia_theta_frob), so there is  *)
(* an idempotent matrix e over asub of trace 1 with e (rhoA fq) = b e, b a   *)
(* lift of y (MLT3_FROB_IDEMPOTENT of FLT/ml_aut_frobidem.ml). The           *)
(* scalar c = <e> U_q of REL2 has residue al q, so b - c is a unit of TP;    *)
(* multiplying REL2 by e on the left gives e (rhoA sg) = <d [u]> e, and the  *)
(* trace <d [u]> = tr (e (rhoA sg)) lies in asub (MLXE_REL_EIGEN_IN_SUBRING; *)
(* the matrix identities are those of MLXE_MAT2_EIGEN_TRACE). The inertia    *)
(* group at q maps onto the units modulo q (FLT/cycloinertia.ml), a          *)
(* Frobenius element acts on the q-th roots of unity by some power, and      *)
(* every unit class has an inverse square root modulo H; so for every unit   *)
(* class a = 1 modulo L DIV q the operator <d a> with d d a in H lies in     *)
(* asub, hence <a> = <d a>^2 does (MLXE_DIAM_ABSTRACT_PRIME). The classes    *)
(* that are 1 modulo N are products of such classes (MLXE_UNITS_GENERATED,   *)
(* by the Chinese remainder theorem, one prime of Q at a time).              *)
(*                                                                           *)
(* The first section holds general lemmas. No constant is defined. The       *)
(* file pins the numeral priorities after its needs lines and restores the   *)
(* overloading interface at its end.                                         *)
(* ========================================================================= *)

let ml_q_psidiam_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLREP_SETTING_BASIC, MLREP_TW_THETA, MLREP_IN_GENS, MLREP_ML_AT_SETUP,    *)
(* MLREP_TWIST_CLASS_EXISTS; ML_IAC_RA82_FROB_EXISTS, ML_IAC_RA107_QN        *)
(* (FLT/ml_q_iacore.ml); the Hecke data and the Galois representations.      *)
needs "FLT/ml_aut_repchi_ring.ml";;
type_invention_error := false;;
(* ML_IAX_TPRING; MLXB_RING_MATRIX_SUBRING, MLXB_INERTIA_IN_GALOIS,          *)
(* MLXB_FROBENIUS_IN_GALOIS.                                                 *)
needs "FLT/ml_q_psitrace.ml";;
type_invention_error := false;;
(* QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER; CYCLOTOMIC_CHARACTER             *)
(* (ANT/cyclotomic_character.ml).                                            *)
needs "FLT/cycloinertia.ml";;
type_invention_error := false;;
(* MLT3_FROB_IDEMPOTENT; RING_MAT2_NORM_TAC, RING_MAT2_EQ_TAC                *)
(* (Library/mat2_algebra.ml).                                                *)
needs "FLT/ml_aut_frobidem.ml";;
type_invention_error := true;;

let ml_q_psidiam_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Matrices over a subring: sums and scalar matrices are those of the ring   *)
(* (for the entries, products and traces see MLXB_RING_MATRIX_SUBRING of     *)
(* FLT/ml_q_psitrace.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

let MLXE_RING_MATRIX_ADD_SUBRING = prove
 (`!(r:A ring) s (m:A^N^M) (n:A^N^M).
        ring_matrix_add (subring_generated r s) m n = ring_matrix_add r m n`,
  REWRITE_TAC[ring_matrix_add; SUBRING_GENERATED]);;

let MLXE_RING_MATRIX_SCALAR_SUBRING = prove
 (`!(r:A ring) s c.
        (ring_matrix_scalar (subring_generated r s) c:A^N^N) =
        ring_matrix_scalar r c`,
  REWRITE_TAC[ring_matrix_scalar; SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices over a commutative ring r. If e f = b e (written with *)
(* the scalar 0 as the instance c = 0 of the next line) then                 *)
(* e (f - c) = (b - c) e for every scalar c; if moreover (f - c) (s - be)    *)
(* = 0, b - c is a unit and e has trace 1, then tr (e s) = be.               *)
(* ------------------------------------------------------------------------- *)

let MLXE_MAT2_SHIFT_EIGEN = prove
 (`!(r:A ring) (e:A^2^2) (f:A^2^2) b c.
        ring_matrix r e /\ ring_matrix r f /\
        b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_matrix_mul r e
          (ring_matrix_add r f
             (ring_matrix_scalar r (ring_neg r (ring_0 r)))) =
        ring_matrix_mul r (ring_matrix_scalar r (ring_sub r b (ring_0 r))) e
        ==> ring_matrix_mul r e
              (ring_matrix_add r f (ring_matrix_scalar r (ring_neg r c))) =
            ring_matrix_mul r (ring_matrix_scalar r (ring_sub r b c)) e`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p1:A`; `p2:A`; `p3:A`; `p4:A`; `f1:A`; `f2:A`; `f3:A`; `f4:A`;
    `b:A`; `c:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
   STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     ASSUME_TAC MP_TAC)))) THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let MLXE_MAT2_MUL_SCALAR_0 = prove
 (`!(r:A ring) (e:A^2^2).
        ring_matrix r e
        ==> ring_matrix_mul r e (ring_matrix_scalar r (ring_0 r)) =
            ring_matrix_scalar r (ring_0 r)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let MLXE_MAT2_SCALAR_UNIT_CANCEL = prove
 (`!(r:A ring) (x:A^2^2) d u.
        ring_matrix r x /\ d IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r u d = ring_1 r /\
        ring_matrix_mul r (ring_matrix_scalar r d) x =
        ring_matrix_scalar r (ring_0 r)
        ==> x = ring_matrix_scalar r (ring_0 r)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`; `x3:A`; `x4:A`; `d:A`; `u:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let MLXE_MAT2_TRACE_SHIFT = prove
 (`!(r:A ring) (e:A^2^2) (s:A^2^2) be.
        ring_matrix r e /\ ring_matrix r s /\ be IN ring_carrier r
        ==> ring_matrix_trace r
              (ring_matrix_mul r e
                (ring_matrix_add r s
                   (ring_matrix_scalar r (ring_neg r be)))) =
            ring_sub r (ring_matrix_trace r (ring_matrix_mul r e s))
                       (ring_mul r be (ring_matrix_trace r e))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_NORM_TAC THEN RING_TAC);;

let MLXE_MAT2_TRACE_SCALAR_0 = prove
 (`!r:A ring.
        ring_matrix_trace r (ring_matrix_scalar r (ring_0 r):A^2^2) =
        ring_0 r`,
  GEN_TAC THEN RING_MAT2_NORM_TAC THEN RING_TAC);;

let MLXE_MAT2_EIGEN_KILL = prove
 (`!(r:A ring) (e:A^2^2) (f:A^2^2) (t:A^2^2) d u.
        ring_matrix r e /\ ring_matrix r f /\ ring_matrix r t /\
        d IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r u d = ring_1 r /\
        ring_matrix_mul r e f =
        ring_matrix_mul r (ring_matrix_scalar r d) e /\
        ring_matrix_mul r f t = ring_matrix_scalar r (ring_0 r)
        ==> ring_matrix_mul r e t = ring_matrix_scalar r (ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MLXE_MAT2_SCALAR_UNIT_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`d:A`; `u:A`] THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul r
      (ring_matrix_mul r (ring_matrix_scalar r d) (e:A^2^2))
      (t:A^2^2):A^2^2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME
   `ring_matrix_mul r (e:A^2^2) (f:A^2^2) =
    ring_matrix_mul r (ring_matrix_scalar r (d:A)) (e:A^2^2)`)) THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul r (e:A^2^2)
      (ring_matrix_mul r (f:A^2^2) (t:A^2^2)):A^2^2` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLXE_MAT2_MUL_SCALAR_0 THEN
    ASM_REWRITE_TAC[]]);;

let MLXE_RING_TRACE_FINISH = prove
 (`!(r:A ring) x be.
        x IN ring_carrier r /\ be IN ring_carrier r /\
        ring_0 r = ring_sub r x (ring_mul r be (ring_1 r))
        ==> x = be`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let MLXE_MAT2_EIGEN_TRACE = prove
 (`!(r:A ring) (e:A^2^2) (f:A^2^2) (s:A^2^2) b c be.
        ring_matrix r e /\ ring_matrix r f /\ ring_matrix r s /\
        b IN ring_carrier r /\ c IN ring_carrier r /\
        be IN ring_carrier r /\ ring_unit r (ring_sub r b c) /\
        ring_matrix_trace r e = ring_1 r /\
        ring_matrix_mul r e
          (ring_matrix_add r f
             (ring_matrix_scalar r (ring_neg r (ring_0 r)))) =
        ring_matrix_mul r (ring_matrix_scalar r (ring_sub r b (ring_0 r)))
                          e /\
        ring_matrix_mul r
          (ring_matrix_add r f (ring_matrix_scalar r (ring_neg r c)))
          (ring_matrix_add r s (ring_matrix_scalar r (ring_neg r be))) =
        ring_matrix_scalar r (ring_0 r)
        ==> ring_matrix_trace r (ring_matrix_mul r e s) = be`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `e:A^2^2`; `f:A^2^2`; `b:A`; `c:A`]
    MLXE_MAT2_SHIFT_EIGEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `e:A^2^2`;
    `ring_matrix_add r (f:A^2^2) (ring_matrix_scalar r (ring_neg r c))`;
    `ring_matrix_add r (s:A^2^2) (ring_matrix_scalar r (ring_neg r be))`;
    `ring_sub r b c:A`; `ring_inv r (ring_sub r b c):A`]
   MLXE_MAT2_EIGEN_KILL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG; RING_SUB;
                 RING_INV; RING_MUL_LINV];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `e:A^2^2`; `s:A^2^2`; `be:A`]
    MLXE_MAT2_TRACE_SHIFT) THEN
  ASM_REWRITE_TAC[MLXE_MAT2_TRACE_SCALAR_0] THEN DISCH_TAC THEN
  MATCH_MP_TAC MLXE_RING_TRACE_FINISH THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The eigenvalue of a relation lies in the subring. Let asub be a subring   *)
(* of tp that is, with the residue map pP of tp, a complete noetherian local *)
(* ring, f and s two by two matrices over asub such that the reduction of f  *)
(* has the two different eigenvalues x, y, and c, be elements of tp with     *)
(* pP c = x and (f - c) (s - be) = 0 over tp. Then be lies in asub: it is    *)
(* the trace of e s, e the idempotent of f for the eigenvalue over y         *)
(* (MLT3_FROB_IDEMPOTENT).                                                   *)
(* ------------------------------------------------------------------------- *)

let MLXE_SUBRING_CARRIER_IMP = prove
 (`!(r:A ring) s x.
        s subring_of r /\ x IN ring_carrier (subring_generated r s)
        ==> x IN s /\ x IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  UNDISCH_TAC `(x:A) IN ring_carrier (subring_generated r s)` THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(s:A->bool) subring_of r` THEN
  REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[]);;

let MLXE_REL_EIGEN_IN_SUBRING = prove
 (`!(tp:E ring) (asub:E->bool) (k:K ring) (pP:E->K) (f:E^2^2) (s:E^2^2)
    c be x y.
        asub subring_of tp /\
        residue_map (tp,k) pP /\
        residue_map (subring_generated tp asub,k) pP /\
        noetherian_ring (subring_generated tp asub) /\
        adically_complete (subring_generated tp asub)
          (ring_kernel (subring_generated tp asub,k) pP) /\
        ring_matrix (subring_generated tp asub) f /\
        ring_matrix (subring_generated tp asub) s /\
        c IN ring_carrier tp /\ be IN ring_carrier tp /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k (ring_matrix_map pP f) = ring_add k x y /\
        ring_matrix_det k (ring_matrix_map pP f) = ring_mul k x y /\
        pP c = x /\
        ring_matrix_mul tp
          (ring_matrix_add tp f (ring_matrix_scalar tp (ring_neg tp c)))
          (ring_matrix_add tp s (ring_matrix_scalar tp (ring_neg tp be))) =
        ring_matrix_scalar tp (ring_0 tp)
        ==> be IN asub`,
  let smth = ISPECL [`tp:E ring`; `asub:E->bool`]
    (INST_TYPE [`:2`,`:N`] MLXB_RING_MATRIX_SUBRING) in
  let sm1 = CONJUNCT1 smth and sm2 = CONJUNCT1(CONJUNCT2 smth) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`subring_generated (tp:E ring) asub`; `k:K ring`; `pP:E->K`;
    `f:E^2^2`; `x:K`; `y:K`] MLT3_FROB_IDEMPOTENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:E^2^2` (X_CHOOSE_THEN `b:E`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC)
         (MP_TAC o SPEC
           `ring_0 (subring_generated (tp:E ring) asub)`)))))))) THEN
  REWRITE_TAC[RING_0] THEN DISCH_THEN(LABEL_TAC "eq0") THEN
  SUBGOAL_THEN
   `ring_matrix tp (e:E^2^2) /\ ring_matrix tp (f:E^2^2) /\
    ring_matrix tp (s:E^2^2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `e:E^2^2` sm1); MP_TAC(SPEC `f:E^2^2` sm1);
      MP_TAC(SPEC `s:E^2^2` sm1)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:E) IN ring_carrier tp` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`tp:E ring`; `asub:E->bool`; `b:E`]
      MLXE_SUBRING_CARRIER_IMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_trace tp (e:E^2^2) = ring_1 tp` ASSUME_TAC THENL
   [MP_TAC(SPEC `e:E^2^2` sm1) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (subring_generated tp asub)
      (ring_matrix_add (subring_generated tp asub) (f:E^2^2)
         (ring_matrix_scalar (subring_generated tp asub)
            (ring_neg (subring_generated tp asub)
               (ring_0 (subring_generated tp asub))))) /\
    ring_matrix (subring_generated tp asub)
      (ring_matrix_scalar (subring_generated tp asub)
         (ring_sub (subring_generated tp asub) b
            (ring_0 (subring_generated tp asub))):E^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG; RING_SUB;
                 RING_0];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`e:E^2^2`;
    `ring_matrix_add (subring_generated tp asub) (f:E^2^2)
       (ring_matrix_scalar (subring_generated tp asub)
          (ring_neg (subring_generated tp asub)
             (ring_0 (subring_generated tp asub))))`] sm2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "m1") THEN
  MP_TAC(SPECL
   [`ring_matrix_scalar (subring_generated tp asub)
       (ring_sub (subring_generated tp asub) (b:E)
          (ring_0 (subring_generated tp asub))):E^2^2`;
    `e:E^2^2`] sm2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "m2") THEN
  USE_THEN "m1" (fun th1 -> USE_THEN "m2" (fun th2 ->
    REMOVE_THEN "eq0" (MP_TAC o REWRITE_RULE[th1; th2]))) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              MLXE_RING_MATRIX_ADD_SUBRING;
              MLXE_RING_MATRIX_SCALAR_SUBRING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit tp (ring_sub tp (b:E) c)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit tp (ring_sub tp (b:E) c) <=>
      ~((pP:E->K) (ring_sub tp b c) = ring_0 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RESIDUE_MAP_UNIT THEN ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (tp:E ring,k:K ring) pP` ASSUME_TAC
    THENL
     [UNDISCH_TAC `residue_map (tp:E ring,k:K ring) pP` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tp:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:E`; `c:E`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(x:K = y)` THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tp:E ring`; `e:E^2^2`; `f:E^2^2`; `s:E^2^2`; `b:E`; `c:E`; `be:E`]
   MLXE_MAT2_EIGEN_TRACE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`e:E^2^2`; `s:E^2^2`] sm2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC
   `ring_matrix_mul (subring_generated tp asub) (e:E^2^2) (s:E^2^2)`
   sm1) THEN
  REWRITE_TAC[RING_MATRIX_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`subring_generated (tp:E ring) asub`;
    `ring_matrix_mul (subring_generated tp asub) (e:E^2^2) (s:E^2^2)`]
   RING_MATRIX_TRACE_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* Units modulo L = q m, q and m coprime: a unit a is the product modulo L   *)
(* of a unit b that is 1 modulo q and a modulo m and a unit c that is a      *)
(* modulo q and 1 modulo m. Hence a set P of residues that contains 1, is    *)
(* closed under products of units and contains the units that are 1 modulo   *)
(* L DIV q, q in a set Q of pairwise coprime factors of L, contains every    *)
(* unit that is 1 modulo L DIV nproduct Q I.                                 *)
(* ------------------------------------------------------------------------- *)

let MLXE_CRT_SPLIT_CONG = prove
 (`!q m a b c:num.
        coprime(q,m) /\ coprime(a,q * m) /\
        (b == 1) (mod q) /\ (b == a) (mod m) /\
        (c == a) (mod q) /\ (c == 1) (mod m)
        ==> coprime(b,q * m) /\ coprime(c,q * m) /\
            (b * c == a) (mod (q * m))`,
  NUMBER_TAC);;

let MLXE_CRT_SPLIT = prove
 (`!q m a.
        ~(q * m = 0) /\ coprime(q,m) /\ a < q * m /\ coprime(a,q * m)
        ==> ?b c. b < q * m /\ coprime(b,q * m) /\
                  (b == 1) (mod q) /\ (b == a) (mod m) /\
                  c < q * m /\ coprime(c,q * m) /\
                  (c == a) (mod q) /\ (c == 1) (mod m) /\
                  (b * c) MOD (q * m) = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `m:num`; `1`; `a:num`] CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`q:num`; `m:num`; `a:num`; `1`] CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`b0 MOD (q * m)`; `c0 MOD (q * m)`] THEN
  SUBGOAL_THEN
   `(b0 MOD (q * m) == 1) (mod q) /\ (b0 MOD (q * m) == a) (mod m) /\
    (c0 MOD (q * m) == a) (mod q) /\ (c0 MOD (q * m) == 1) (mod m)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`b0:num`; `q * m`] CONG_MOD) THEN
    MP_TAC(SPECL [`c0:num`; `q * m`] CONG_MOD) THEN
    MAP_EVERY UNDISCH_TAC
     [`(b0:num == 1) (mod q)`; `(b0:num == a) (mod m)`;
      `(c0:num == a) (mod q)`; `(c0:num == 1) (mod m)`] THEN
    SPEC_TAC(`b0 MOD (q * m)`,`b:num`) THEN
    SPEC_TAC(`c0 MOD (q * m)`,`c:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`q:num`; `m:num`; `a:num`; `b0 MOD (q * m)`; `c0 MOD (q * m)`]
   MLXE_CRT_SPLIT_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT_EQ; CONG_MOD_LT]);;

let MLXE_UNITS_GENERATED = prove
 (`!L (Q:num->bool) (P:num->bool).
        ~(L = 0) /\
        (!q m. q IN Q /\ L = q * m ==> coprime(q,m)) /\
        (!a. a < L /\ (a == 1) (mod L) ==> P a) /\
        (!a b. a < L /\ coprime(a,L) /\ b < L /\ coprime(b,L) /\ P a /\ P b
               ==> P((a * b) MOD L)) /\
        (!q m a. q IN Q /\ L = q * m /\ a < L /\ coprime(a,L) /\
                 (a == 1) (mod m)
                 ==> P a)
        ==> !s. FINITE s
                ==> s SUBSET Q
                    ==> !N. L = N * nproduct s I
                            ==> !a. a < L /\ coprime(a,L) /\
                                    (a == 1) (mod N)
                                    ==> P a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hq")
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "hmul")
     (LABEL_TAC "hpr"))))) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; MULT_CLAUSES; EMPTY_SUBSET] THEN
    X_GEN_TAC `N:num` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    USE_THEN "h1" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN X_GEN_TAC `N:num` THEN
  SUBGOAL_THEN
   `nproduct (q INSERT s) I = q * nproduct (s:num->bool) I`
  SUBST1_TAC THENL [ASM_SIMP_TAC[NPRODUCT_CLAUSES; I_THM]; ALL_TAC] THEN
  ABBREV_TAC `t = nproduct (s:num->bool) I` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `L = q * (N * t) /\ L = (N * q) * t` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  USE_THEN "hq" (MP_TAC o SPECL [`q:num`; `N * t`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`q:num`; `N * t`; `a:num`] MLXE_CRT_SPLIT) THEN
  REWRITE_TAC[SYM(ASSUME `L = q * (N * t)`)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `c:num`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_THEN `(b * c) MOD L = a` (SUBST1_TAC o SYM) THEN
  USE_THEN "hmul" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `N * q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`coprime(q,N * t)`; `(b:num == 1) (mod q)`;
      `(b:num == a) (mod (N * t))`; `(a:num == 1) (mod N)`] THEN
    CONV_TAC NUMBER_RULE;
    USE_THEN "hpr" (MP_TAC o SPECL [`q:num`; `N * t`; `c:num`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity in an algebraically closed field of characteristic 0 that  *)
(* is Galois over its prime field: powers with congruent exponents; an       *)
(* element of the Galois group raises the q-th roots of unity to a power w   *)
(* prime to q, which can be chosen congruent to q modulo any M prime to q;   *)
(* the inertia group at a place over q has an element that raises them to    *)
(* any given power a prime to q.                                             *)
(* ------------------------------------------------------------------------- *)

let MLXE_RING_POW_CONG = prove
 (`!(r:A ring) z L m n.
        z IN ring_carrier r /\ ring_pow r z L = ring_1 r /\
        (m == n) (mod L)
        ==> ring_pow r z m = ring_pow r z n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ring_pow r (z:A) i = ring_pow r z (i MOD L)`
   (fun th -> ONCE_REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(SPECL [`i:num`; `L:num`] (CONJUNCT2 DIVISION_SIMP)) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_MUL_LID;
                 RING_POW];
    FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [CONG]) THEN REFL_TAC]);;

let MLXE_GALOIS_ROOT_POWER = prove
 (`!(qb:A ring) q M fq.
        qbar_setting qb /\ prime q /\ coprime(q,M) /\
        fq IN group_carrier(galois_group (subfield_generated qb {},qb) I)
        ==> ?w. (w == q) (mod M) /\ coprime(w,q * M) /\
                !z. z IN ring_carrier qb /\ ring_pow qb z q = ring_1 qb
                    ==> fq z = ring_pow qb z w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `z0:A`; `fq:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c0 = cyclotomic_character (qb:A ring) q fq` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "act")) THEN
  MP_TAC(SPEC `q:num` UNIT_GROUP_INTEGER_MOD_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `w0:num`; `q:num`]
    CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(w:num == w0) (mod q)`; `(w:num == q) (mod M)`;
      `coprime(w0:num,q)`; `coprime(q:num,M)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  REMOVE_THEN "act" (MP_TAC o SPEC `z:A`) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MLXE_RING_POW_CONG THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(w:num == w0) (mod q)` THEN CONV_TAC NUMBER_RULE);;

let MLXE_INERTIA_ROOT_POWER = prove
 (`!(qb:A ring) q v m a.
        qbar_setting qb /\ prime q /\ valuation_lies_over qb (v,m) q /\
        coprime(a,q)
        ==> ?sg. sg IN group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                           (subring_generated qb v) m) /\
                 !z. z IN ring_carrier qb /\ ring_pow qb z q = ring_1 qb
                     ==> sg z = ring_pow qb z a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `1`;
    `&(a MOD q):int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[EXP_1] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `a MOD q` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ; COPRIME_LMOD];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sg:A->A` THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:A` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of units; a rearrangement of a square.                           *)
(* ------------------------------------------------------------------------- *)

let MLXE_UNIT_GROUP_MUL = prove
 (`!(r:A ring) x y.
        x IN group_carrier(unit_group r) /\ y IN group_carrier(unit_group r)
        ==> ring_mul r x y IN group_carrier(unit_group r) /\
            x IN ring_carrier r /\ y IN ring_carrier r`,
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_UNIT_MUL; RING_UNIT_IN_CARRIER]);;

let MLXE_RING_SQUARE_REARRANGE = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r x y) (ring_mul r x y) =
            ring_mul r (ring_mul r (ring_mul r x x) y) y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Conjuncts of an antecedent as labelled assumptions. *)
let rec MLXE_LABELS_TAC (labs:string list) : thm_tactic =
  fun th ->
    match labs with
      [] -> ALL_TAC
    | [l] -> LABEL_TAC l th
    | l::rest -> CONJUNCTS_THEN2 (LABEL_TAC l) (MLXE_LABELS_TAC rest) th;;

(* ========================================================================= *)
(* THE DIAMONDS IN A SUBRING, IN ABSTRACT FORM: a ring tp of operators with  *)
(* a subring asub, operators dia d of the unit classes d modulo L and uq q   *)
(* of the primes q of a set Q, a representation rhoA over asub, and the      *)
(* relation REL2 as a hypothesis. No Hecke ring occurs.                      *)
(* ========================================================================= *)

let mlxe_parse s =
  let itf = !the_interface in
  let tie = !type_invention_error in
  (prioritize_num(); type_invention_error := true;
   let tm = try parse_term s
            with ex -> (the_interface := itf; type_invention_error := tie;
                        raise ex) in
   the_interface := itf; type_invention_error := tie; tm);;

let mlxe_abs_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlxe_abs_gq = "(galois_group " ^ mlxe_abs_q0 ^ " I)";;
let mlxe_abs_un = "group_carrier(unit_group(integer_mod_ring L))";;
let mlxe_abs_sub = "(subring_generated (tp:E ring) asub)";;
let mlxe_abs_m2 x y =
  "(ring_mul (integer_mod_ring L) (" ^ x ^ ") (" ^ y ^ "))";;
let mlxe_abs_roots s n =
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb ==> " ^ s ^
  " z = ring_pow qb z " ^ n ^ ")";;

(* The seventeen clauses of the abstract setting. *)
let mlxe_abs_hyps =
  "qbar_setting (qb:A ring) /\\ ~(L = 0) /\\ " ^
  "(!q. q IN (Q:num->bool) ==> prime q /\\ q divides L /\\ " ^
  "coprime(q,L DIV q)) /\\ " ^
  "(asub:E->bool) subring_of (tp:E ring) /\\ " ^
  "residue_map (tp,(k:K ring)) (pP:E->K) /\\ " ^
  "residue_map (" ^ mlxe_abs_sub ^ ",k) pP /\\ " ^
  "noetherian_ring " ^ mlxe_abs_sub ^ " /\\ " ^
  "adically_complete " ^ mlxe_abs_sub ^ " (ring_kernel (" ^ mlxe_abs_sub ^
  ",k) pP) /\\ " ^
  "(!s. s IN group_carrier " ^ mlxe_abs_gq ^ " ==> ring_matrix " ^
  mlxe_abs_sub ^ " ((rhoA:(A->A)->E^2^2) s) /\\ " ^
  "ring_matrix_map pP (rhoA s) = (rb:(A->A)->K^2^2) s) /\\ " ^
  "(!q v m f. q IN Q /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "is_frobenius_at " ^ mlxe_abs_q0 ^ " I (v,m) q f " ^
  "==> (alq:num->K) q IN ring_carrier k /\\ " ^
  "?y. y IN ring_carrier k /\\ ~(alq q = y) /\\ " ^
  "ring_matrix_trace k (rb f) = ring_add k (alq q) y /\\ " ^
  "ring_matrix_det k (rb f) = ring_mul k (alq q) y) /\\ " ^
  "(!q. q IN Q ==> (uq:num->E) q IN ring_carrier tp /\\ " ^
  "pP (uq q) = alq q) /\\ " ^
  "(!d. d IN " ^ mlxe_abs_un ^ " ==> (dia:int->E) d IN ring_carrier tp /\\ " ^
  "pP (dia d) = ring_1 k) /\\ " ^
  "(!d d'. d IN " ^ mlxe_abs_un ^ " /\\ d' IN " ^ mlxe_abs_un ^
  " ==> dia " ^ mlxe_abs_m2 "d" "d'" ^
  " = ring_mul tp (dia d) (dia d')) /\\ " ^
  "(!d. d IN (hs:int->bool) ==> dia d = ring_1 tp) /\\ " ^
  "hs subgroup_of unit_group(integer_mod_ring L) /\\ " ^
  "(!x. x IN " ^ mlxe_abs_un ^ " ==> ?d. d IN " ^ mlxe_abs_un ^ " /\\ " ^
  mlxe_abs_m2 (mlxe_abs_m2 "d" "d") "x" ^ " IN hs) /\\ " ^
  "(!q v m fq sg u d w e. q IN Q /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "sg IN group_carrier(inertia_group " ^ mlxe_abs_q0 ^
  " I (subring_generated qb v) m) /\\ " ^
  "(u == 1) (mod (L DIV q)) /\\ " ^ mlxe_abs_roots "sg" "u" ^ " /\\ " ^
  "(&u rem &L) IN " ^ mlxe_abs_un ^ " /\\ d IN " ^ mlxe_abs_un ^ " /\\ " ^
  mlxe_abs_m2 (mlxe_abs_m2 "d" "d") "&u rem &L" ^ " IN hs /\\ " ^
  "is_frobenius_at " ^ mlxe_abs_q0 ^ " I (v,m) q fq /\\ " ^
  "(w == q) (mod (L DIV q)) /\\ " ^ mlxe_abs_roots "fq" "w" ^ " /\\ " ^
  "(&w rem &L) IN " ^ mlxe_abs_un ^ " /\\ e IN " ^ mlxe_abs_un ^ " /\\ " ^
  mlxe_abs_m2 (mlxe_abs_m2 "e" "e") "&w rem &L" ^ " IN hs " ^
  "==> ring_matrix_mul tp (ring_matrix_add tp (rhoA fq) " ^
  "(ring_matrix_scalar tp (ring_neg tp (ring_mul tp (dia e) (uq q))))) " ^
  "(ring_matrix_add tp (rhoA sg) (ring_matrix_scalar tp (ring_neg tp " ^
  "(dia " ^ mlxe_abs_m2 "d" "&u rem &L" ^ ")))) = " ^
  "ring_matrix_scalar tp (ring_0 tp))";;

let mlxe_abs_binders =
  "(qb:A ring) (rb:(A->A)->K^2^2) (k:K ring) (tp:E ring) (asub:E->bool) " ^
  "(pP:E->K) (rhoA:(A->A)->E^2^2) L (hs:int->bool) (dia:int->E) " ^
  "(Q:num->bool) (uq:num->E) (alq:num->K)";;

let mlxe_abs_labels =
  ["qbar"; "lnz"; "qs"; "sub"; "rtp"; "rsub"; "noe"; "cpl"; "rho"; "eig";
   "uqs"; "diac"; "mul"; "triv"; "hsg"; "sqrt"; "rel"];;

(* ------------------------------------------------------------------------- *)
(* One prime q of Q: for a unit class a = 1 modulo L DIV q the operator      *)
(* dia a lies in asub. There are an inertia element sg at q that raises the  *)
(* q-th roots of unity to the power a, a Frobenius element fq, raising them  *)
(* to a power w = q modulo L DIV q, and classes d, ee with d d a and         *)
(* ee ee w in hs; the relation and MLXE_REL_EIGEN_IN_SUBRING put dia (d a)   *)
(* into asub, and dia a = dia (d a) dia (d a).                               *)
(* ------------------------------------------------------------------------- *)

let MLXE_DIAM_ABSTRACT_PRIME = prove
 (mlxe_parse
   ("!" ^ mlxe_abs_binders ^ " q a. " ^ mlxe_abs_hyps ^
    " /\\ q IN Q /\\ a < L /\\ coprime(a,L) /\\ " ^
    "(a == 1) (mod (L DIV q)) ==> dia (&a) IN asub"),
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLXE_LABELS_TAC
   (mlxe_abs_labels @ ["qin"; "alt"; "acop"; "acong"])) THEN
  USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `q * (L DIV q) = L` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:num) divides L` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] ML_IAC_RA82_FROB_EXISTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `fq:A->A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MLXB_FROBENIUS_IN_GALOIS) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `L DIV q`; `fq:A->A`]
    MLXE_GALOIS_ROOT_POWER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fact")))) THEN
  SUBGOAL_THEN `coprime(a:num,q)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`coprime(a:num,L)`; `(q:num) divides L`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `a:num`]
    MLXE_INERTIA_ROOT_POWER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sact"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MLXB_INERTIA_IN_GALOIS) THEN
  SUBGOAL_THEN
   `(&a:int) IN group_carrier(unit_group(integer_mod_ring L)) /\
    &a rem &L = (&a:int) /\
    (&w rem &L:int) IN group_carrier(unit_group(integer_mod_ring L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; INT_OF_NUM_REM; MOD_LT] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `w MOD L` THEN ASM_REWRITE_TAC[MOD_LT_EQ; COPRIME_LMOD]];
    ALL_TAC] THEN
  USE_THEN "sqrt" (MP_TAC o SPEC `&a:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "sqrt" (MP_TAC o SPEC `&w rem &L:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:int` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "rel" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `a:num`;
    `d:int`; `w:num`; `ee:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r2") THEN
  USE_THEN "eig" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
  USE_THEN "rho" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(fq:A->A) IN
      group_carrier(galois_group (subfield_generated qb {},qb) I)`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(sg:A->A) IN
      group_carrier(galois_group (subfield_generated qb {},qb) I)`))) THEN
  USE_THEN "uqs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "diac" (MP_TAC o SPEC `ee:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring L`; `d:int`; `&a:int`]
    MLXE_UNIT_GROUP_MUL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "diac" (MP_TAC o SPEC
   `ring_mul (integer_mod_ring L) d (&a)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "diac" (MP_TAC o SPEC `&a:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (tp:E ring,k:K ring) pP` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (tp:E ring,k:K ring) pP` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul tp ((dia:int->E) ee) ((uq:num->E) q) IN ring_carrier tp /\
    (pP:E->K) (ring_mul tp (dia ee) (uq q)) = (alq:num->K) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`tp:E ring`; `k:K ring`; `pP:E->K`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(dia:int->E) ee`; `(uq:num->E) q`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace k
      (ring_matrix_map (pP:E->K) ((rhoA:(A->A)->E^2^2) fq)) =
    ring_add k ((alq:num->K) q) y /\
    ring_matrix_det k (ring_matrix_map pP (rhoA fq)) =
    ring_mul k (alq q) y`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tp:E ring`; `asub:E->bool`; `k:K ring`; `pP:E->K`;
    `(rhoA:(A->A)->E^2^2) fq`; `(rhoA:(A->A)->E^2^2) sg`;
    `ring_mul tp ((dia:int->E) ee) ((uq:num->E) q)`;
    `(dia:int->E) (ring_mul (integer_mod_ring L) d (&a))`;
    `(alq:num->K) q`; `y:K`] MLXE_REL_EIGEN_IN_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(dia:int->E) (&a) =
    ring_mul tp (dia (ring_mul (integer_mod_ring L) d (&a)))
                (dia (ring_mul (integer_mod_ring L) d (&a)))`
  SUBST1_TAC THENL
   [ALL_TAC; MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`ring_mul (integer_mod_ring L) d (&a)`;
    `ring_mul (integer_mod_ring L) d (&a)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring L)
      (ring_mul (integer_mod_ring L) d (&a))
      (ring_mul (integer_mod_ring L) d (&a)) =
    ring_mul (integer_mod_ring L)
      (ring_mul (integer_mod_ring L) (ring_mul (integer_mod_ring L) d d)
                (&a)) (&a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLXE_RING_SQUARE_REARRANGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring L) (ring_mul (integer_mod_ring L) d d) (&a)
    IN group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL
   [USE_THEN "hsg" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`ring_mul (integer_mod_ring L) (ring_mul (integer_mod_ring L) d d)
       (&a)`; `&a:int`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "triv" (MP_TAC o SPEC
   `ring_mul (integer_mod_ring L) (ring_mul (integer_mod_ring L) d d)
      (&a)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* All the unit classes that are 1 modulo N, L = N * nproduct Q I: the       *)
(* operators dia d lie in asub (MLXE_UNITS_GENERATED applied to the set of   *)
(* the residues a with dia a in asub).                                       *)
(* ------------------------------------------------------------------------- *)

let MLXE_UNIT_CLASS = prove
 (`!L b. ~(L = 0) /\ b < L /\ coprime(b,L)
         ==> (&b:int) IN group_carrier(unit_group(integer_mod_ring L))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `b:num` THEN
  ASM_REWRITE_TAC[]);;

let MLXE_DIV_FACTOR = prove
 (`!L q m. prime q /\ L = q * m ==> L DIV q = m`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIV_MULT THEN
  ASM_MESON_TAC[PRIME_IMP_NZ]);;

let MLXE_DIAM_ABSTRACT = prove
 (mlxe_parse
   ("!" ^ mlxe_abs_binders ^ ". " ^ mlxe_abs_hyps ^ " /\\ FINITE Q " ^
    "==> !N d. L = N * nproduct Q I /\\ d IN " ^ mlxe_abs_un ^ " /\\ " ^
    "(d == &1) (mod &N) ==> dia d IN asub"),
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLXE_LABELS_TAC (mlxe_abs_labels @ ["qfin"])) THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `(d:int) IN group_carrier(unit_group(integer_mod_ring L))` THEN
  MP_TAC(SPEC `L:num` UNIT_GROUP_INTEGER_MOD_RING) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM num_congruent]) THEN
  MP_TAC(ISPECL
   [`L:num`; `Q:num->bool`; `\a:num. (dia:int->E) (&a) IN (asub:E->bool)`]
   MLXE_UNITS_GENERATED) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `Q:num->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
    ANTS_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `m:num`] THEN STRIP_TAC THEN
    USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`L:num`; `q:num`; `m:num`] MLXE_DIV_FACTOR) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `coprime(q,L DIV q)` THEN REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&b:int) = ring_1 (integer_mod_ring L)` SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `(b:num == 1) (mod L)` THEN REWRITE_TAC[CONG] THEN
      ASM_SIMP_TAC[MOD_LT];
      ALL_TAC] THEN
    USE_THEN "triv" (MP_TAC o SPEC `ring_1 (integer_mod_ring L)`) THEN
    ANTS_TAC THENL
     [USE_THEN "hsg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[UNIT_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:num`; `c:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(&((b * c) MOD L):int) = ring_mul (integer_mod_ring L) (&b) (&c)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_MUL; INT_OF_NUM_REM];
      ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`&b:int`; `&c:int`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MLXE_UNIT_CLASS THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `m:num`; `b:num`] THEN STRIP_TAC THEN
  USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `k:K ring`; `tp:E ring`;
    `asub:E->bool`; `pP:E->K`; `rhoA:(A->A)->E^2^2`; `L:num`;
    `hs:int->bool`; `dia:int->E`; `Q:num->bool`; `uq:num->E`;
    `alq:num->K`; `q:num`; `b:num`] MLXE_DIAM_ABSTRACT_PRIME) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `m:num`] MLXE_DIV_FACTOR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE DIAMONDS AT Q IN THE TRACE ALGEBRA: the instance of the abstract form *)
(* at the Hecke ring of the quotient of the Taylor-Wiles module by a         *)
(* character of the diamonds.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The statements are long: they are built from the following pieces of     *)
(* text (X = the type of the elements of the Taylor-Wiles module, E = X -> X *)
(* that of the elements of its Hecke ring; XQ, EQ the same for the quotient  *)
(* by a character of the diamonds) and parsed by mlxe_parse.                 *)
(* ------------------------------------------------------------------------- *)

let mlxer_x = "((int^2^2->R)#((num+int->num)->R)->bool)";;
let mlxer_e = "(" ^ mlxer_x ^ "->" ^ mlxer_x ^ ")";;
let mlxer_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlxer_gq = "(galois_group (subfield_generated (qb:A ring) {},qb) I)";;
let mlxer_lv = "(cohcarrier_tw_level N Q)";;
let mlxer_un = "(group_carrier(unit_group(integer_mod_ring " ^ mlxer_lv ^
               ")))";;
let mlxer_tp gn = if gn then "(Tp:num->bool)" else "{}";;
let mlxer_vq gn = if gn then "(Tp UNION Q)" else "Q";;
let mlxer_hq gn = "(cohcarrier_tw_units p " ^ mlxer_lv ^ " " ^ mlxer_vq gn ^
                  ")";;
let mlxer_th = "(ia_tw_theta (thetabar:num+int->K) Q (al:num->K))";;
let mlxer_ml gn = "(cohcarrier_tw_ml (r:R ring) p N " ^ mlxer_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxer_th ^ ")";;
let mlxer_tt gn = "(cohcarrier_tw_hecke_ring (r:R ring) p N " ^ mlxer_tp gn ^
  " Q sp (k:K ring) (alg:R->K) " ^ mlxer_th ^ ")";;
let mlxer_fr = "(cohcarrier_ml_at_frac (r:R ring) " ^ mlxer_lv ^
               " sp (k:K ring) (alg:R->K) " ^ mlxer_th ^ ")";;
let mlxer_hop gn t =
  "(RESTRICTION (group_carrier(FST " ^ mlxer_ml gn ^ ")) (SND " ^
  mlxer_ml gn ^ " (" ^ mlxer_fr ^ " (poly_var r (" ^ t ^ ")))))";;
let mlxer_m3 x y z =
  "(ring_mul (integer_mod_ring " ^ mlxer_lv ^ ") (ring_mul (integer_mod_ring "
  ^ mlxer_lv ^ ") (" ^ x ^ ") (" ^ y ^ ")) (" ^ z ^ "))";;
let mlxer_m2 x y =
  "(ring_mul (integer_mod_ring " ^ mlxer_lv ^ ") (" ^ x ^ ") (" ^ y ^ "))";;
let mlxer_cl u = "(&" ^ u ^ " rem &" ^ mlxer_lv ^ ")";;
let mlxer_setting gn =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ ring_homomorphism ((r:R ring),k) (alg:R->K) /\\ " ^
  "IMAGE alg (ring_carrier r) = ring_carrier k /\\ " ^
  "ia2_ca_hyp r /\\ DVR r /\\ ring_char r = 0 /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ " ^
  "(!t. (thetabar:num+int->K) t IN ring_carrier k) /\\ " ^
  "(!d. thetabar (INR d) = ring_1 k) /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlxer_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlxer_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlxer_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlxer_gq ^ " /\\ " ^
  "{left_coset " ^ mlxer_gq ^ " s u | s | s IN group_carrier " ^ mlxer_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlxer_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
  "(matrix_action k rb)) /\\ " ^
  "~(N = 0) /\\ " ^
  (if gn then "(!v. v IN (Tp:num->bool) ==> prime v /\\ v divides N /\\ " ^
              "~((v * v) divides N)) /\\ " else "") ^
  "(!l. prime l /\\ l divides N * p " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "ia_theta_frob qb rb k sp thetabar /\\ " ^
  "(!l. prime l /\\ l IN sp " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
  "ia_tw_alpha k thetabar Q (al:num->K) /\\ " ^
  "ia_modular_level r N sp k alg thetabar /\\ " ^
  "ml_non_eisenstein k sp thetabar /\\ " ^
  "p IN sp /\\ (!q. prime q /\\ q divides N ==> q IN sp)" ^
  (if gn then " /\\ ~(p IN Tp)" else "");;
let mlxer_binders gn =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N " ^
  (if gn then "(Tp:num->bool) " else "") ^
  "(Q:num->bool) (sp:num->bool) (k:K ring) (alg:R->K) " ^
  "(thetabar:num+int->K) n (al:num->K)";;
let mlxer_inertia_core qs =
  "q IN " ^ qs ^ " /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "sg IN group_carrier(inertia_group " ^ mlxer_q0 ^
  " I (subring_generated qb v) m) /\\ " ^
  "(u == 1) (mod (" ^ mlxer_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> sg z = ring_pow qb z u)";;
let mlxer_inertia_side gn qs =
  mlxer_inertia_core qs ^ " /\\ d IN " ^ mlxer_un ^ " /\\ " ^
  mlxer_m3 "d" "d" (mlxer_cl "u") ^ " IN " ^ mlxer_hq gn;;
let mlxer_minus rg m s =
  "(ring_matrix_add " ^ rg ^ " (" ^ m ^ ") (ring_matrix_scalar " ^ rg ^
  " (ring_neg " ^ rg ^ " " ^ s ^ ")))";;
let mlxer_zero rg = "ring_matrix_scalar " ^ rg ^ " (ring_0 " ^ rg ^ ")";;
let mlxer_rel2 gn rg w rho =
  "(!q v m fq sg u d w e. " ^ mlxer_inertia_side gn "Q" ^ " /\\ " ^
  "is_frobenius_at " ^ mlxer_q0 ^ " I (v,m) q fq /\\ " ^
  "(w == q) (mod (" ^ mlxer_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> fq z = ring_pow qb z w) /\\ e IN " ^ mlxer_un ^ " /\\ " ^
  mlxer_m3 "e" "e" (mlxer_cl "w") ^ " IN " ^ mlxer_hq gn ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlxer_minus rg (rho ^ " fq")
    ("(ring_mul " ^ rg ^ " " ^ w (mlxer_hop gn "INR e") ^ " " ^
     w (mlxer_hop gn "INL q") ^ ")") ^ " " ^
  mlxer_minus rg (rho ^ " sg")
    (w (mlxer_hop gn ("INR " ^ mlxer_m2 "d" (mlxer_cl "u")))) ^
  " = " ^ mlxer_zero rg ^ ")";;
let mlxer_allgens = "cohcarrier_gens " ^ mlxer_lv ^ " sp";;
let mlxe_q0 = mlxer_q0 and mlxe_gq = mlxer_gq and mlxe_lv = mlxer_lv;;
let mlxe_xq = "(" ^ mlxer_x ^ "->bool)";;
let mlxe_eq = "(" ^ mlxe_xq ^ "->" ^ mlxe_xq ^ ")";;
let mlxe_dt = "(cohcarrier_tw_diamonds_at " ^ mlxe_lv ^ " Tp)";;
let mlxe_mp = "(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxer_th ^ " " ^ mlxe_dt ^ " (psi:int->R))";;
let mlxe_tp = "(cohcarrier_tw_char_hecke_ring (r:R ring) p N Tp Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlxer_th ^ " " ^ mlxe_dt ^ " (psi:int->R))";;
let mlxe_aq = "(cohcarrier_ml_at_ring (r:R ring) " ^ mlxe_lv ^
  " sp (k:K ring) (alg:R->K) " ^ mlxer_th ^ ")";;
let mlxe_pop pp = "(RESTRICTION (group_carrier(FST " ^ mlxe_mp ^ ")) (SND " ^
  mlxe_mp ^ " (" ^ pp ^ ")))";;
let mlxe_hopp pp = "(RESTRICTION (group_carrier(FST " ^ mlxer_ml true ^
  ")) (SND " ^ mlxer_ml true ^ " (" ^ pp ^ ")))";;
let mlxe_pho t = mlxe_pop (mlxer_fr ^ " (poly_var r (" ^ t ^ "))");;
let mlxe_pco c = mlxe_pop (mlxer_fr ^ " (poly_const r (" ^ c ^ "))");;
let mlxe_npt = "&(nproduct Tp I)";;
let mlxe_psiconds =
  "(!d. (psi:int->R) d IN ring_carrier r) /\\ " ^
  "(!d d'. (d == d') (mod " ^ mlxe_npt ^ ") ==> psi d = psi d') /\\ " ^
  "(!d d'. coprime(d," ^ mlxe_npt ^ ") /\\ coprime(d'," ^ mlxe_npt ^ ") " ^
  "==> psi (d * d') = ring_mul r (psi d) (psi d')) /\\ " ^
  "psi (&1) = ring_1 r /\\ " ^
  "(!d. coprime(d," ^ mlxe_npt ^ ") ==> ring_pow r (psi d) p = ring_1 r)";;
let mlxe_pp_hyps =
  "residue_map (" ^ mlxe_tp ^ ",k) (pP:" ^ mlxe_eq ^ "->K) /\\ " ^
  "(!c. c IN ring_carrier r ==> pP " ^ mlxe_pco "c" ^ " = alg c) /\\ " ^
  "(!t. t IN " ^ mlxer_allgens ^ " ==> pP " ^ mlxe_pho "t" ^ " = " ^
  mlxer_th ^ " t) /\\ " ^
  "adically_complete " ^ mlxe_tp ^ " (ring_kernel (" ^ mlxe_tp ^ ",k) pP)";;
let mlxe_pr_hyps =
  "ring_homomorphism (" ^ mlxer_tt true ^ "," ^ mlxe_tp ^ ") (pr:" ^
  mlxer_e ^ "->" ^ mlxe_eq ^ ") /\\ " ^
  "(!P. P IN ring_carrier " ^ mlxe_aq ^ " ==> pr " ^ mlxe_hopp "P" ^ " = " ^
  mlxe_pop "P" ^ ")";;
(* The trace algebra: sa is the name of its variable (asub in the *)
(* lemmas). *)
let mlxe_ar sa =
  "(subring_generated " ^ mlxe_tp ^ " (" ^ sa ^ ":" ^ mlxe_eq ^ "->bool))";;
let mlxe_ker rg pm = "(ring_kernel (" ^ rg ^ ",k) " ^ pm ^ ")";;
let mlxe_wpr (s:string) = "(pr " ^ s ^ ")";;
let mlxe_as_hyps sa =
  "(" ^ sa ^ ":" ^ mlxe_eq ^ "->bool) subring_of " ^ mlxe_tp ^ " /\\ " ^
  "(!c. c IN ring_carrier r ==> " ^ mlxe_pco "c" ^ " IN " ^ sa ^ ") /\\ " ^
  "noetherian_ring " ^ mlxe_ar sa ^ " /\\ residue_map (" ^ mlxe_ar sa ^
  ",k) pP /\\ adically_complete " ^ mlxe_ar sa ^ " " ^
  mlxe_ker (mlxe_ar sa) "pP";;
let mlxe_asb sa =
  "(" ^ sa ^ ":" ^ mlxe_eq ^ "->bool) (rhoA:(A->A)->" ^ mlxe_eq ^ "^2^2)";;

(* ------------------------------------------------------------------------- *)
(* General lemmas for the instance: a root of a quadratic over a field, the  *)
(* primes of a Taylor-Wiles set against the level, the diamonds at Q.        *)
(* ------------------------------------------------------------------------- *)

let MLXE_FIELD_QUADRATIC_ROOT = prove
 (`!(k:K ring) a x y.
        field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
        y IN ring_carrier k /\
        ring_add k (ring_pow k a 2) (ring_mul k x y) =
        ring_mul k (ring_add k x y) a
        ==> a = x \/ a = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_sub k a x:K`; `ring_sub k a y:K`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC);;

let MLXE_TW_LEVEL_COPRIME = prove
 (`!N (Q:num->bool) q.
        FINITE Q /\ (!x. x IN Q ==> prime x /\ coprime(x,N)) /\ q IN Q
        ==> q divides N * nproduct Q I /\
            coprime(q,(N * nproduct Q I) DIV q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q /\ coprime(q,N)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `N * q * nproduct (Q DELETE q) I = q * N * nproduct (Q DELETE q) I`
  SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[COPRIME_RMUL] THEN
  MP_TAC(ISPECL [`I:num->num`; `q:num`; `Q DELETE (q:num)`]
    (CONJUNCT1 COPRIME_NPRODUCT_EQ)) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_DELETE; I_THM] THEN X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC]);;

let MLXE_TW_LEVEL_DIV = prove
 (`!N (Q:num->bool).
        ~(cohcarrier_tw_level N Q = 0)
        ==> cohcarrier_tw_level N Q DIV nproduct Q I = N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0; DE_MORGAN_THM] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[DIV_MULT]);;

let MLXE_DIAMONDS_AT_VIEW = prove
 (`!N (Q:num->bool).
        ~(cohcarrier_tw_level N Q = 0)
        ==> !d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q <=>
                d IN group_carrier
                  (unit_group(integer_mod_ring (cohcarrier_tw_level N Q))) /\
                (d == &1) (mod &N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP MLXE_TW_LEVEL_DIV) THEN REFL_TAC);;

let MLXE_TW_SET_LEVEL = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n
    (Q:num->bool) N.
        tw_set qb k rb Sg p n Q /\
        (!l. prime l /\ l divides N * p
             ==> ideal_generated
                   (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb l} IN Sg)
        ==> FINITE Q /\
            !q. q IN Q
                ==> prime q /\ q divides cohcarrier_tw_level N Q /\
                    coprime(q,cohcarrier_tw_level N Q DIV q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "qn" (MATCH_MP ML_IAC_RA107_QN th) THEN
    MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[tw_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qall")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "qall" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_tw_level] THEN
  MATCH_MP_TAC MLXE_TW_LEVEL_COPRIME THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "qall" (MP_TAC o SPEC `x:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    USE_THEN "qn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The value al q is one of the two distinct eigenvalues of a Frobenius    *)
(* element at a prime q of a Taylor-Wiles set.                               *)

let MLXE_TW_EIGEN = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n
    (Q:num->bool) (sp:num->bool) (thetabar:num+int->K) (al:num->K).
        field k /\
        tw_set qb k rb Sg p n Q /\
        ia_tw_alpha k thetabar Q al /\
        ia_theta_frob qb rb k sp thetabar /\
        (!l. prime l /\ l IN sp
             ==> ideal_generated
                   (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb l} IN Sg)
        ==> !q v m f.
                q IN Q /\ valuation_lies_over qb (v,m) q /\
                is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                ==> al q IN ring_carrier k /\
                    ?y. y IN ring_carrier k /\ ~(al q = y) /\
                        ring_matrix_trace k (rb f) = ring_add k (al q) y /\
                        ring_matrix_det k (rb f) = ring_mul k (al q) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set; ia_tw_alpha; ia_theta_frob] THEN
  DISCH_THEN(MLXE_LABELS_TAC ["fld"; "tw"; "alq"; "frob"; "sgsp"]) THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "tw" (MP_TAC o SPEC `q:num` o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]))))) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:K` (X_CHOOSE_THEN `x2:K`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((q:num) IN sp)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "sgsp" (MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "frob" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  USE_THEN "alq" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(al:num->K) q`; `x1:K`; `x2:K`]
    MLXE_FIELD_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `x2:K` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `x1:K` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]]]);;

(* The matrices of an adic representation have their entries in the ring. *)

let MLXE_ADIC_REP_MATRIX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h a j r
        ==> !s. s IN group_carrier(galois_group (k,l) h)
                ==> ring_matrix a (r s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the statement, with the three facts of the Hecke ring   *)
(* of the quotient that are used (its elements are operators of the          *)
(* localized polynomial ring; the diamonds multiply; they are 1 on H), as    *)
(* one term with free variables: a lemma on them is mlxe_core_goal c.        *)
(* ------------------------------------------------------------------------- *)

let mlxe_diam_hyps sa =
  mlxer_setting true ^ " /\\ " ^ mlxe_psiconds ^ " /\\ " ^ mlxe_pp_hyps ^
  " /\\ " ^ mlxe_pr_hyps ^ " /\\ " ^ mlxe_as_hyps sa ^ " /\\ " ^
  "galois_rep_adic " ^ mlxe_q0 ^ " I " ^ mlxe_ar sa ^ " " ^
  mlxe_ker (mlxe_ar sa) "pP" ^ " rhoA /\\ (!s. s IN group_carrier " ^
  mlxe_gq ^ " ==> ring_matrix_map pP (rhoA s) = rb s) /\\ " ^
  mlxer_rel2 true mlxe_tp mlxe_wpr "rhoA";;

let mlxe_diam_concl sa =
  "(!d. d IN cohcarrier_tw_diamonds_at " ^ mlxe_lv ^ " Q ==> " ^
  mlxe_pho "INR d" ^ " IN " ^ sa ^ ")";;

let mlxe_t0 =
  "(!P. P IN ring_carrier " ^ mlxe_aq ^ " ==> " ^ mlxe_pop "P" ^
  " IN ring_carrier " ^ mlxe_tp ^ ")";;

let mlxe_t5 =
  "(!d d'. d IN " ^ mlxer_un ^ " /\\ d' IN " ^ mlxer_un ^ " ==> " ^
  mlxe_pho ("INR " ^ mlxer_m2 "d" "d'") ^ " = ring_mul " ^ mlxe_tp ^ " " ^
  mlxe_pho "INR d" ^ " " ^ mlxe_pho "INR d'" ^ ")";;

let mlxe_t6 =
  "(!d. d IN " ^ mlxer_hq true ^ " ==> " ^ mlxe_pho "INR d" ^
  " = ring_1 " ^ mlxe_tp ^ ")";;

let mlxe_core_ant =
  mlxe_parse (mlxe_diam_hyps "asub" ^ " /\\ " ^ mlxe_t0 ^ " /\\ " ^
              mlxe_t5 ^ " /\\ " ^ mlxe_t6);;

let mlxe_core_vars =
  map (fun s -> find (fun v -> fst(dest_var v) = s) (frees mlxe_core_ant))
   ["qb"; "rb"; "Sg"; "r"; "p"; "N"; "Tp"; "Q"; "sp"; "k"; "alg";
    "thetabar"; "n"; "al"; "psi"; "pP"; "pr"; "asub"; "rhoA"];;

let mlxe_core_goal c =
  list_mk_forall(mlxe_core_vars,mk_imp(mlxe_core_ant,c));;

(* The labels of the fifty-five conjuncts. *)
let mlxe_core_labels =
  ["pprime"; "podd"; "kfield"; "kfin"; "kchar"; "alghom"; "algim";
   "cahyp"; "rdvr"; "rchar"; "pnonunit"; "thcar"; "thinr"; "qbar";
   "sgfin"; "spfin"; "resrep"; "absirr"; "eigs"; "dihed"; "nnz"; "tps";
   "sgn"; "thfrob"; "sgsp"; "nge"; "twset"; "twal"; "modlev"; "noneis";
   "pinsp"; "nsp"; "pnottp";
   "psicar"; "psicong"; "psimul"; "psione"; "psipow";
   "pres"; "pconst"; "pgens"; "tpcpl";
   "prhom"; "prop";
   "assub"; "asconst"; "asnoe"; "asres"; "ascpl";
   "adic"; "red"; "rel2"; "t0"; "t5"; "t6"];;

let MLXE_CORE_INTRO_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MLXE_LABELS_TAC mlxe_core_labels);;

(* ------------------------------------------------------------------------- *)
(* The abstract form at the instance: tp the Hecke ring of the quotient, L   *)
(* the Taylor-Wiles level, hs the group H, dia d and uq q the operators of   *)
(* the diamond of d and of the generator at q; its eighteen clauses.         *)
(* ------------------------------------------------------------------------- *)

let mlxe_i_tp = mlxe_parse mlxe_tp;;
let mlxe_i_lv = mlxe_parse mlxe_lv;;
let mlxe_i_hq = mlxe_parse (mlxer_hq true);;
let mlxe_i_th = mlxe_parse mlxer_th;;
let mlxe_i_as = mlxe_parse ("(asub:" ^ mlxe_eq ^ "->bool)");;
let mlxe_i_pp = mlxe_parse ("(pP:" ^ mlxe_eq ^ "->K)");;
let mlxe_i_rho = mlxe_parse ("(rhoA:(A->A)->" ^ mlxe_eq ^ "^2^2)");;
let mlxe_i_dia = mlxe_parse ("\\d:int. " ^ mlxe_pho "INR d");;
let mlxe_i_uq = mlxe_parse ("\\q:num. " ^ mlxe_pho "INL q");;

let mlxe_abs_inst =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL
     [`qb:A ring`; `rb:(A->A)->K^2^2`; `k:K ring`; mlxe_i_tp; mlxe_i_as;
      mlxe_i_pp; mlxe_i_rho; mlxe_i_lv; mlxe_i_hq; mlxe_i_dia;
      `Q:num->bool`; mlxe_i_uq; `al:num->K`] MLXE_DIAM_ABSTRACT);;

let mlxe_abs_clauses = conjuncts(lhand(concl mlxe_abs_inst));;

if length mlxe_abs_clauses = 18 && length(frees mlxe_core_ant) = 19
then () else failwith "ml_q_psidiam: the clauses of the instance";;

(* The first consequences of the setting (MLREP_SETTING_BASIC). *)
let MLXE_CORE_BASIC_TAC : tactic =
  MP_TAC(SPEC_ALL MLREP_SETTING_BASIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MLXE_LABELS_TAC
   ["bdisj"; "blnz"; "bdiv"; "bhsg"; "bthcar"; "bres"; "bnoe"; "bcpl";
    "bpker"; "bnontriv"]);;

(* The fractions of the variables of the generators lie in the localized    *)
(* polynomial ring (MLREP_ML_AT_SETUP): label frgen.                         *)
let MLXE_CORE_GENS_TAC : tactic =
  MLXE_CORE_BASIC_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; mlxe_i_lv; mlxe_i_hq; `sp:num->bool`; `k:K ring`;
    `alg:R->K`; mlxe_i_th] MLREP_ML_AT_SETUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "bthcar" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "frgen" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2);;

(* The primes of Q against the level (MLXE_TW_SET_LEVEL): labels qfin, qs. *)
let MLXE_CORE_QS_TAC : tactic =
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`] MLXE_TW_SET_LEVEL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qfin") (LABEL_TAC "qs"));;

(* A clause that is one of the hypotheses. *)
let mlxe_core_direct c =
  prove(mlxe_core_goal c,
        REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
          ACCEPT_TAC(find (fun t -> aconv (concl t) c) (CONJUNCTS th))));;

(* ------------------------------------------------------------------------- *)
(* The clauses that are not hypotheses, each as a lemma on the hypotheses.   *)
(* ------------------------------------------------------------------------- *)

let MLXE_CORE_LEVEL_NZ = prove
 (mlxe_core_goal (el 1 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_BASIC_TAC THEN
  USE_THEN "blnz" ACCEPT_TAC);;

let MLXE_CORE_HSG = prove
 (mlxe_core_goal (el 14 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_BASIC_TAC THEN
  USE_THEN "bhsg" ACCEPT_TAC);;

let MLXE_CORE_PRIMES = prove
 (mlxe_core_goal (el 2 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_QS_TAC THEN
  USE_THEN "qs" ACCEPT_TAC);;

let MLXE_CORE_QFIN = prove
 (mlxe_core_goal (el 17 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_QS_TAC THEN
  USE_THEN "qfin" ACCEPT_TAC);;

(* The matrices of rhoA are over the subring and reduce to those of rb. *)
let MLXE_CORE_RHO = prove
 (mlxe_core_goal (el 8 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "adic" (MP_TAC o MATCH_MP MLXE_ADIC_REP_MATRIX) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "red" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The eigenvalues of a Frobenius element at a prime of Q. *)
let MLXE_CORE_EIGEN = prove
 (mlxe_core_goal (el 9 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `sp:num->bool`;
    `thetabar:num+int->K`; `al:num->K`] MLXE_TW_EIGEN) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The operator at a prime q of Q lies in the ring and has residue al q. *)
let MLXE_CORE_UQ = prove
 (mlxe_core_goal (el 10 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_GENS_TAC THEN MLXE_CORE_QS_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN (mlxe_parse ("INL q IN " ^ mlxer_allgens)) ASSUME_TAC THENL
   [REWRITE_TAC[MLREP_IN_GENS] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "frgen" (MP_TAC o SPEC `INL q:num+int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "t0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "pgens" (MP_TAC o SPEC `INL q:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL MLREP_TW_THETA))) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* The operator of a diamond lies in the ring and has residue 1. *)
let MLXE_CORE_DIA = prove
 (mlxe_core_goal (el 11 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_GENS_TAC THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN (mlxe_parse ("INR d IN " ^ mlxer_allgens)) ASSUME_TAC THENL
   [REWRITE_TAC[MLREP_IN_GENS] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "frgen" (MP_TAC o SPEC `INR d:num+int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "t0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "pgens" (MP_TAC o SPEC `INR d:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MLREP_TW_THETA] THEN USE_THEN "thinr" MATCH_ACCEPT_TAC]);;

(* Every unit class has an inverse square root modulo H. *)
let MLXE_CORE_SQRT = prove
 (mlxe_core_goal (el 15 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_BASIC_TAC THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC MLREP_TWIST_CLASS_EXISTS THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The relation: the restriction pr takes the operators of the generators   *)
(* on the Taylor-Wiles module to those on the quotient.                      *)
let MLXE_CORE_REL = prove
 (mlxe_core_goal (el 16 mlxe_abs_clauses),
  MLXE_CORE_INTRO_TAC THEN MLXE_CORE_GENS_TAC THEN MLXE_CORE_QS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
    `d:int`; `w:num`; `ee:int`] THEN
  STRIP_TAC THEN
  USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   (mlxe_parse
     ("!t. t IN " ^ mlxer_allgens ^ " ==> (pr:" ^ mlxer_e ^ "->" ^
      mlxe_eq ^ ") " ^ mlxer_hop true "t" ^ " = " ^ mlxe_pho "t"))
   (LABEL_TAC "prgen") THENL
   [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    USE_THEN "prop" MATCH_MP_TAC THEN USE_THEN "frgen" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "prgen" (MP_TAC o SPEC `INR ee:num+int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MLREP_IN_GENS] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "g1")] THEN
  USE_THEN "prgen" (MP_TAC o SPEC `INL q:num+int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MLREP_IN_GENS] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "g2")] THEN
  USE_THEN "prgen" (MP_TAC o SPEC
   (mlxe_parse ("INR " ^ mlxer_m2 "d" (mlxer_cl "u") ^ ":num+int"))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MLREP_IN_GENS] THEN
    MP_TAC(ISPECL
     [mlxe_parse ("integer_mod_ring " ^ mlxer_lv); `d:int`;
      mlxe_parse (mlxer_cl "u")] MLXE_UNIT_GROUP_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    DISCH_THEN(LABEL_TAC "g3")] THEN
  USE_THEN "rel2" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
    `d:int`; `w:num`; `ee:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "g1" (fun th1 -> USE_THEN "g2" (fun th2 -> USE_THEN "g3"
   (fun th3 ->
      DISCH_THEN(ACCEPT_TAC o PURE_REWRITE_RULE[th1; th2; th3])))));;

(* ------------------------------------------------------------------------- *)
(* MLXE_DIAM_CORE: the diamonds at Q lie in the subring; the hypotheses are  *)
(* those of ML_IAX_DIAM and the three facts of the Hecke ring.               *)
(* ------------------------------------------------------------------------- *)

let mlxe_core_clause_thms =
  [mlxe_core_direct (el 0 mlxe_abs_clauses); MLXE_CORE_LEVEL_NZ;
   MLXE_CORE_PRIMES; mlxe_core_direct (el 3 mlxe_abs_clauses);
   mlxe_core_direct (el 4 mlxe_abs_clauses);
   mlxe_core_direct (el 5 mlxe_abs_clauses);
   mlxe_core_direct (el 6 mlxe_abs_clauses);
   mlxe_core_direct (el 7 mlxe_abs_clauses);
   MLXE_CORE_RHO; MLXE_CORE_EIGEN; MLXE_CORE_UQ; MLXE_CORE_DIA;
   mlxe_core_direct (el 12 mlxe_abs_clauses);
   mlxe_core_direct (el 13 mlxe_abs_clauses);
   MLXE_CORE_HSG; MLXE_CORE_SQRT; MLXE_CORE_REL; MLXE_CORE_QFIN];;

let MLXE_DIAM_CORE = prove
 (mlxe_core_goal (mlxe_parse (mlxe_diam_concl "asub")),
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let cls = map (fun l -> MP (SPEC_ALL l) th) mlxe_core_clause_thms in
    X_GEN_TAC `d:int` THEN
    REWRITE_TAC[MATCH_MP MLXE_DIAMONDS_AT_VIEW (el 1 cls)] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SPECL [`N:num`; `d:int`]
     (MP mlxe_abs_inst (end_itlist CONJ cls)))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* ML_IAX_DIAM: the diamonds at Q lie in the trace algebra As. The three     *)
(* facts of MLXE_DIAM_CORE on the Hecke ring of the quotient are conjuncts   *)
(* of ML_IAX_TPRING (FLT/ml_q_psitrace.ml), whose hypotheses, the            *)
(* setting and the conditions on psi, are among those of the statement.      *)
(* ========================================================================= *)

(* A conjunction from theorems that hold its conjuncts. *)
let mlxe_conj_prove (ths:thm list) =
  let rec prove_it tm =
    try find (fun th -> aconv (concl th) tm) ths
    with Failure _ ->
      let l,r = dest_conj tm in CONJ (prove_it l) (prove_it r) in
  prove_it;;

let ML_IAX_DIAM =
  let tm = mlxe_parse
   ("!" ^ mlxer_binders true ^ " (psi:int->R) pP pr " ^ mlxe_asb "As" ^
    ". " ^ mlxe_diam_hyps "As" ^ " ==> " ^ mlxe_diam_concl "As") in
  let avs,bod = strip_forall tm in
  let ant,con = dest_imp bod in
  let ths = CONJUNCTS(ASSUME ant) in
  let tpr = SPECL (fst(chop_list 15 avs)) ML_IAX_TPRING in
  let facts = CONJUNCTS(MP tpr (mlxe_conj_prove ths (lhand(concl tpr)))) in
  let core = SPECL avs MLXE_DIAM_CORE in
  let th = MP core (mlxe_conj_prove (ths @ facts) (lhand(concl core))) in
  let res = GENL avs (DISCH ant th) in
  if aconv (concl res) tm && aconv (concl th) con then res
  else failwith "ML_IAX_DIAM: not the statement";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the setting of type_invention_error.            *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_q_psidiam_saved_interface;;
type_invention_error := ml_q_psidiam_saved_tie;;
