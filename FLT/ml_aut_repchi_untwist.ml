(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE UNTWISTING OF THE           *)
(* REPRESENTATION OVER THE TRACE RING OF A TAYLOR-WILES LEVEL.               *)
(*                                                                           *)
(* The data are those of FLT/ml_aut_repchi_ring.ml: the Hecke ring TT        *)
(* of a Taylor-Wiles level L = cohcarrier_tw_level N Q with its operators    *)
(* hop t (T_l or U_l at INL l, the diamond <d> at INR d), the trace ring Tr  *)
(* inside it, the group H = cohcarrier_tw_units p L (Tp UNION                *)
(* Q) of unit classes, and residue maps pT of Tr and pF of TT with the       *)
(* values alg on the scalars and th on the generators.                       *)
(*                                                                           *)
(*   MLREP_UNTWIST_ANY  under the setting, for EVERY representation rho      *)
(*      over the trace ring that is adic for the kernel of pT, reduces to    *)
(*      rb, has the twisted traces <d> T_l (d d l in H) and determinant l at *)
(*      the Frobenius elements at the primes l outside sp not dividing L, is *)
(*      unramified outside L p, unipotent on inertia at the primes dividing  *)
(*      N exactly once (other than p, outside Tp) and satisfies the          *)
(*      relations REL1, REL2 at the primes of Tp UNION Q and of Q, there is  *)
(*      a representation rhu over TT, adic for the kernel of pF, that        *)
(*      reduces to rb, has trace T_l and determinant l <l> at the Frobenius  *)
(*      elements at the primes l outside sp not dividing L p, is unramified  *)
(*      outside L p, satisfies (rhu sg - 1) (rhu sg - <u>) = 0 for inertia   *)
(*      elements sg at the primes q of Tp UNION Q (sg raises the q-th roots  *)
(*      of unity to the power u, u = 1 modulo L DIV q) and                   *)
(*      (rhu fq - U_q) (rhu sg - <u>) = 0 for Frobenius elements fq at the   *)
(*      primes q of Q, is unipotent on inertia where rho is, and of which    *)
(*      rho is the twist: rho s = <e> rhu s whenever s raises the roots of   *)
(*      unity of order L to the power w and e e w lies in H.                 *)
(*                                                                           *)
(* How the proof goes. The units modulo H form a group of odd order, so for  *)
(* a unit class x the diamond <d> of a class d with d d x in H does not      *)
(* depend on d (MLRPD_DIAMOND_ROOT_UNIQUE: if d d x and d' d' x lie in H     *)
(* then so does the square of d d' x, hence d d' x itself, and <d'> is the   *)
(* inverse of <d> <x> as <d> is), and be x = <d x>, the inverse of <d>, is   *)
(* a homomorphism of the unit classes into the units of TT that is trivial   *)
(* on H (MLRPD_TWIST_CHARACTER). Composed with the cyclotomic character      *)
(* modulo L of the Galois group it is a character of finite level            *)
(* (MLRPD_CYCLOTOMIC_TWIST), and rhu s = be (chi s) rho s is adic over TT    *)
(* by GALOIS_REP_ADIC_TWIST, rho being adic over TT because the              *)
(* kernel of pT lies in the kernel of pF (MLRPD_GALOIS_REP_ADIC_SUBRING).    *)
(* The clauses on rhu follow from those on rho and the value of the          *)
(* cyclotomic character: an element that raises the roots of unity of order  *)
(* L to the power w has the class of w (MLRPD_CYCLOTOMIC_CHARACTER_EQ); a    *)
(* Frobenius element at a prime l not dividing L raises them to the power l  *)
(* (MLRPD_FROBENIUS_ROOT_OF_UNITY, by QBAR_CYCLOTOMIC_CONGRUENCE) and an     *)
(* inertia element at q fixes the roots of unity of order prime to q         *)
(* (MLRPD_INERTIA_ROOT_OF_UNITY, by QBAR_CYCLOTOMIC_INERTIA), so at a prime  *)
(* q dividing L exactly once its exponent is determined by its action on the *)
(* q-th roots of unity (MLRPD_INERTIA_EXPONENT), and it lies in H at a prime *)
(* of N outside Tp UNION Q. The relations pass from rho to rhu by the        *)
(* identity                                                                  *)
(* (c x - c a) (c' y - c' b) = c c' (x - a) (y - b) for matrices x, y and    *)
(* scalars (MLRPD_MATRIX_RELATION_TWIST). The statement is proved with the   *)
(* Hecke ring and the operators as variables (MLRPD_UNTWIST_CORE:            *)
(* the pieces of text of FLT/ml_aut_repchi_ring.ml under its flag            *)
(* mlrep_abstract) and follows by instantiation and MLREP_RING.              *)
(* ========================================================================= *)

(* Loading. The one needs line with its reason (the files that are
   cited, FLT/galrep.ml, galrepcond.ml, cyclochar.ml, qbarclosure.ml,
   cohlevel.ml and the library, are in its closure). *)

let ml_aut_repchi_untwist_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLREP_RING, MLREP_SETTING_BASIC, MLREP_GS_SUBSET, MLREP_IN_GENS,
   MLREP_TW_THETA, MLREP_TWIST_CLASS_EXISTS; the pieces of text of the
   statements *)
needs "FLT/ml_aut_repchi_ring.ml";;
type_invention_error := true;;

let ml_aut_repchi_untwist_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Matrices over a subring: the unit matrix, scalar matrices, sums,          *)
(* products, traces and determinants of matrices over subring_generated r s  *)
(* are those over r.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLRPD_MATRIX_OPS_SUBRING = prove
 (`(!(r:A ring) s.
        ring_matrix_1 (subring_generated r s):A^N^N = ring_matrix_1 r) /\
   (!(r:A ring) s c.
        ring_matrix_scalar (subring_generated r s) c:A^N^N =
        ring_matrix_scalar r c) /\
   (!(r:A ring) s (m1:A^N^M) m2.
        ring_matrix_add (subring_generated r s) m1 m2 =
        ring_matrix_add r m1 m2)`,
  REWRITE_TAC[ring_matrix_1; ring_matrix_scalar; ring_matrix_add;
              CONJUNCT2 SUBRING_GENERATED]);;

let MLRPD_MATRIX_SUBRING = prove
 (`!(r:A ring) s (m1:A^N^N) (m2:A^N^N).
        ring_matrix (subring_generated r s) m1 /\
        ring_matrix (subring_generated r s) m2
        ==> ring_matrix r m1 /\
            ring_matrix_mul (subring_generated r s) m1 m2 =
            ring_matrix_mul r m1 m2 /\
            ring_matrix_trace (subring_generated r s) m1 =
            ring_matrix_trace r m1 /\
            ring_matrix_det (subring_generated r s) m1 =
            ring_matrix_det r m1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated (r:A ring) s,r) (\x. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`;
                 `m1:A^N^N`; `m2:A^N^N`] RING_MATRIX_MAP_MUL) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`;
                 `m1:A^N^N`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`;
                 `m1:A^N^N`] RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`;
                 `m1:A^N^N`] RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_ID] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalar multiples of matrices: (c m1) (c' m2) = (c c') (m1 m2),            *)
(* c (m - a) = c m - c a, and a relation (x - a) (y - b) = 0 gives the       *)
(* relation (c x - c a) (c' y - c' b) = 0.                                   *)
(* ------------------------------------------------------------------------- *)

let MLRPD_MATRIX_SCALAR_MUL_MUL = prove
 (`!(r:A ring) c c' (m1:A^N^N) (m2:A^N^N).
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_scalar r c) m1)
              (ring_matrix_mul r (ring_matrix_scalar r c') m2) =
            ring_matrix_mul r (ring_matrix_scalar r (ring_mul r c c'))
                              (ring_matrix_mul r m1 m2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_scalar r c:A^N^N) /\
    ring_matrix r (ring_matrix_scalar r c':A^N^N)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (m1:A^N^N)
      (ring_matrix_mul r (ring_matrix_scalar r c') (m2:A^N^N)) =
    ring_matrix_mul r (ring_matrix_scalar r c') (ring_matrix_mul r m1 m2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_SCALAR;
               RING_MUL; RING_MATRIX_SCALAR_MUL]);;

let MLRPD_MATRIX_SCALAR_MUL_MINUS = prove
 (`!(r:A ring) c a (m:A^N^N).
        c IN ring_carrier r /\ a IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
              (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r a))) =
            ring_matrix_add r
              (ring_matrix_mul r (ring_matrix_scalar r c) m)
              (ring_matrix_scalar r (ring_neg r (ring_mul r c a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_scalar r c:A^N^N) /\
    ring_matrix r (ring_matrix_scalar r (ring_neg r a):A^N^N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_ADD; RING_MATRIX_SCALAR_MUL;
               RING_NEG; RING_MUL_RNEG]);;

let MLRPD_MATRIX_RELATION_TWIST = prove
 (`!(r:A ring) c c' a b (x:A^N^N) (y:A^N^N).
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_matrix r x /\ ring_matrix r y /\
        ring_matrix_mul r
          (ring_matrix_add r x (ring_matrix_scalar r (ring_neg r a)))
          (ring_matrix_add r y (ring_matrix_scalar r (ring_neg r b))) =
        ring_matrix_scalar r (ring_0 r)
        ==> ring_matrix_mul r
              (ring_matrix_add r
                (ring_matrix_mul r (ring_matrix_scalar r c) x)
                (ring_matrix_scalar r (ring_neg r (ring_mul r c a))))
              (ring_matrix_add r
                (ring_matrix_mul r (ring_matrix_scalar r c') y)
                (ring_matrix_scalar r (ring_neg r (ring_mul r c' b)))) =
            ring_matrix_scalar r (ring_0 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MLRPD_MATRIX_SCALAR_MUL_MINUS] THEN
  SUBGOAL_THEN
   `ring_matrix r
     (ring_matrix_add r (x:A^N^N) (ring_matrix_scalar r (ring_neg r a))) /\
    ring_matrix r
     (ring_matrix_add r (y:A^N^N) (ring_matrix_scalar r (ring_neg r b)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLRPD_MATRIX_SCALAR_MUL_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_MUL; RING_0; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Two elements with product 1 are units.                                    *)
(* ------------------------------------------------------------------------- *)

let MLRPD_RING_UNIT_OF_MUL_1 = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r a b = ring_1 r
        ==> ring_unit r a /\ ring_unit r b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`] RING_UNIT_MUL_EQ) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]));;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism of the subring generated by a set s that agrees on s  *)
(* with a homomorphism of the whole ring agrees with it on the subring.      *)
(* ------------------------------------------------------------------------- *)

let MLRPD_HOMOMORPHISMS_EQ_SUBRING = prove
 (`!(f:A->B) f' r r' s.
        ring_homomorphism (subring_generated r s,r') f /\
        ring_homomorphism (r,r') f' /\
        (!x. x IN ring_carrier r /\ x IN s ==> f x = f' x)
        ==> !x. x IN ring_carrier(subring_generated r s) ==> f x = f' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `f':A->B`; `subring_generated (r:A ring) s`;
                 `r':B ring`; `s:A->bool`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    SIMP_TAC[SUBRING_GENERATED_IDEMPOT; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A representation that is adic over the subring generated by a set, for    *)
(* an ideal j of it, is adic over the whole ring for every ideal that        *)
(* contains j.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLRPD_GALOIS_REP_ADIC_SUBRING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) s j j' (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h (subring_generated a s) j r /\
        ring_ideal (subring_generated a s) j /\ ring_ideal a j' /\
        j SUBSET j'
        ==> galois_rep_adic (k,l) h a j' r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `subring_generated (a:R ring) s`;
    `j:R->bool`; `a:R ring`; `j':R->bool`; `\x:R. x`; `r:(B->B)->R^N^N`]
   GALOIS_REP_ADIC_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_ID; IMAGE_ID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity and exponents. A root of unity of order dividing m has     *)
(* equal powers at exponents that are congruent modulo m, and in an          *)
(* algebraically closed field of characteristic 0 the converse holds: if     *)
(* z^w = z^u for all z with z^m = 1 then w = u modulo m (there is a          *)
(* primitive root).                                                          *)
(* ------------------------------------------------------------------------- *)

let MLRPD_ROOT_POW_DIVIDES = prove
 (`!(r:A ring) z m n.
        z IN ring_carrier r /\ ring_pow r z m = ring_1 r /\ m divides n
        ==> ring_pow r z n = ring_1 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_POW_EQ_1] THEN MESON_TAC[DIVIDES_TRANS]);;

let MLRPD_ROOT_POW_EQ = prove
 (`!(r:A ring) z m w u.
        z IN ring_carrier r /\ ring_pow r z m = ring_1 r /\ (w == u) (mod m)
        ==> ring_pow r z w = ring_pow r z u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `m:num`; `w:num`]
    RING_POW_MOD_ORDER_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `m:num`; `u:num`]
    RING_POW_MOD_ORDER_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  AP_TERM_TAC THEN ASM_REWRITE_TAC[GSYM CONG]);;

let MLRPD_ROOT_POW_CONG = prove
 (`!(k:A ring) m w u.
        algebraically_closed_field k /\ ring_char k = 0 /\ ~(m = 0) /\
        (!z. z IN ring_carrier k /\ ring_pow k z m = ring_1 k
             ==> ring_pow k z w = ring_pow k z u)
        ==> (w == u) (mod m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides m) <=> m = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:num`; `u:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* An algebraic closure of the rationals (qbar_setting): the facts used      *)
(* below. Inertia and Frobenius elements lie in the Galois group. A number   *)
(* prime to n gives a unit class modulo n.                                   *)
(* ------------------------------------------------------------------------- *)

let MLRPD_QBAR_FACTS = prove
 (`!k:A ring.
        qbar_setting k
        ==> algebraically_closed_field k /\ ring_char k = 0 /\ field k /\
            integral_domain k /\
            field_extension (subfield_generated k {},k) I`,
  GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN; GALOIS_IMP_FIELD_EXTENSION]);;

let MLRPD_INERTIA_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w m ga.
        ga IN group_carrier(inertia_group (k,l) h w m)
        ==> ga IN group_carrier(galois_group (k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MLRPD_FROBENIUS_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v m p f.
        is_frobenius_at (k,l) h (v,m) p f
        ==> f IN group_carrier(galois_group (k,l) h)`,
  SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* In an algebraic closure k of the rationals, for a valuation subring v     *)
(* with maximal ideal m over a prime q and n not divisible by q: an inertia  *)
(* element at (v,m) fixes the n-th roots of unity, and a Frobenius element   *)
(* at (v,m) raises them to the power q (QBAR_CYCLOTOMIC_INERTIA and          *)
(* QBAR_CYCLOTOMIC_CONGRUENCE, with the inertia group of the valuation ring  *)
(* in the place of the one of the ring of integers).                         *)
(* ------------------------------------------------------------------------- *)

let MLRPD_INERTIA_ROOT_OF_UNITY = prove
 (`!(k:A ring) v m q n ga z.
        qbar_setting k /\ prime q /\ valuation_lies_over k (v,m) q /\
        ga IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        ~(q divides n) /\ z IN ring_carrier k /\ ring_pow k z n = ring_1 k
        ==> ga z = z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `n:num`;
                 `ga:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let MLRPD_FROBENIUS_ROOT_OF_UNITY = prove
 (`!(k:A ring) v m q n f z.
        qbar_setting k /\ prime q /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        ~(q divides n) /\ z IN ring_carrier k /\ ring_pow k z n = ring_1 k
        ==> f z = ring_pow k z q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `n:num`;
                 `f:A->A`; `q:num`] QBAR_CYCLOTOMIC_CONGRUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLRPD_FROBENIUS_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [is_frobenius_at]) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
        VALUATION_SUBRING_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MLRPD_UNIT_CLASS = prove
 (`!n u. coprime(u,n)
         ==> &u rem &n IN group_carrier(unit_group(integer_mod_ring n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM] THEN
  ASM_REWRITE_TAC[GSYM num_coprime]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character modulo n of an element ga of the Galois group    *)
(* of an algebraic closure k of the rationals: ga raises the n-th roots of   *)
(* unity to a power w prime to n, and the character is the class of w; an    *)
(* element that raises them to the power w has the class of w; an element    *)
(* that fixes one primitive n-th root of unity has the class 1.              *)
(* ------------------------------------------------------------------------- *)

let MLRPD_CYCLOTOMIC_EXPONENT = prove
 (`!(k:A ring) n ga.
        qbar_setting k /\ ~(n = 0) /\
        ga IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ?w. coprime(w,n) /\
                cyclotomic_character k n ga = &w rem &n /\
                &w rem &n IN group_carrier(unit_group(integer_mod_ring n)) /\
                (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                     ==> ga z = ring_pow k z w)`,
  REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] QBAR_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act" o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `cyclotomic_character (k:A ring) n ga IN
    group_carrier(unit_group(integer_mod_ring n))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. cyclotomic_character (k:A ring) n ga = &x /\ x < n /\ coprime(x,n)`
  (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC
     `cyclotomic_character (k:A ring) n ga IN
      group_carrier(unit_group(integer_mod_ring n))` THEN
    ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&a rem &n:int = &a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  EXISTS_TAC `a:num` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `cyclotomic_character (k:A ring) n ga IN
      group_carrier(unit_group(integer_mod_ring n))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    REMOVE_THEN "act" (MP_TAC o SPECL [`ga:A->A`; `z:A`]) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]]);;

let MLRPD_CYCLOTOMIC_CHARACTER_EQ = prove
 (`!(k:A ring) n ga w.
        qbar_setting k /\ ~(n = 0) /\
        ga IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        &w rem &n IN group_carrier(unit_group(integer_mod_ring n)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> ga z = ring_pow k z w)
        ==> cyclotomic_character k n ga = &w rem &n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPD_QBAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) ga` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `ga:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z0:A`; `ga:A->A`; `&w rem &n:int`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `z0:A`; `w:num`] RING_POW_MOD_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `z0:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[]);;

let MLRPD_CYCLOTOMIC_CHARACTER_FINITE_LEVEL = prove
 (`!(k:A ring) n.
        qbar_setting k /\ ~(n = 0)
        ==> ?z. z IN ring_carrier k /\
                !ga. ga IN group_carrier
                            (galois_group(subfield_generated k {},k) I) /\
                     ga z = z
                     ==> cyclotomic_character k n ga =
                         ring_1(integer_mod_ring n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPD_QBAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `z0:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ga:A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) ga` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `ga:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z0:A`; `ga:A->A`;
                 `ring_1(integer_mod_ring n)`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `unit_group(integer_mod_ring n)` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 UNIT_GROUP)];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `z0:A`; `1:num`] RING_POW_MOD_ORDER) THEN
  ASM_SIMP_TAC[RING_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism be of the unit classes modulo n into the units of a ring   *)
(* gives the character ga |-> be (chi ga) of the Galois group: a             *)
(* homomorphism at finite level (trivial on the elements that fix a          *)
(* primitive n-th root of unity).                                            *)
(* ------------------------------------------------------------------------- *)

let MLRPD_CYCLOTOMIC_TWIST = prove
 (`!(k:A ring) n (tt:B ring) (be:int->B).
        qbar_setting k /\ ~(n = 0) /\
        group_homomorphism (unit_group(integer_mod_ring n),unit_group tt) be
        ==> group_homomorphism
             (galois_group(subfield_generated k {},k) I,unit_group tt)
             (\ga. be (cyclotomic_character k n ga)) /\
            galois_rep_finite_level (subfield_generated k {},k) I
             (unit_group tt) (\ga. be (cyclotomic_character k n ga))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `unit_group(integer_mod_ring n)`; `unit_group (tt:B ring)`;
      `cyclotomic_character (k:A ring) n`; `be:int->B`]
     GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] QBAR_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
    REWRITE_TAC[galois_rep_finite_level] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`]
      MLRPD_CYCLOTOMIC_CHARACTER_FINITE_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{z0:A}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING;
                    FORALL_UNWIND_THM2] THEN
    X_GEN_TAC `ga:A->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character (k:A ring) n ga = ring_1(integer_mod_ring n)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of an inertia element at a prime q on the roots of unity:    *)
(* it is 1 modulo every t prime to q.                                        *)
(* ------------------------------------------------------------------------- *)

let MLRPD_INERTIA_EXPONENT_AWAY = prove
 (`!(k:A ring) n q v m ga w t.
        qbar_setting k /\ prime q /\ valuation_lies_over k (v,m) q /\
        ga IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> ga z = ring_pow k z w) /\
        t divides n /\ ~(t = 0) /\ ~(q divides t)
        ==> (w == 1) (mod t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "act") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPD_QBAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `w:num`; `1:num`]
    MLRPD_ROOT_POW_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `t:num`; `ga:A->A`;
    `z:A`] MLRPD_INERTIA_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "act" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLRPD_ROOT_POW_DIVIDES THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[SYM th])]);;

(* ------------------------------------------------------------------------- *)
(* An inertia element at a prime q that raises the q-th roots of unity to    *)
(* the power u, u = 1 modulo l with l prime to q, raises the roots of unity  *)
(* of order q l to the power u, and u is prime to q l.                       *)
(* ------------------------------------------------------------------------- *)

let MLRPD_INERTIA_EXPONENT = prove
 (`!(k:A ring) q l v m ga u.
        qbar_setting k /\ prime q /\ ~(l = 0) /\ coprime(q,l) /\
        valuation_lies_over k (v,m) q /\
        ga IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        (u == 1) (mod l) /\
        (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
             ==> ga z = ring_pow k z u)
        ==> &u rem &(q * l) IN
            group_carrier(unit_group(integer_mod_ring(q * l))) /\
            (!z. z IN ring_carrier k /\ ring_pow k z (q * l) = ring_1 k
                 ==> ga z = ring_pow k z u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPD_QBAR_FACTS) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q * l = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `q divides q * l /\ l divides q * l` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `~(q divides l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ga IN group_carrier(galois_group (subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated (k:A ring) v`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q * l:num`; `ga:A->A`]
    MLRPD_CYCLOTOMIC_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "act" o CONJUNCT2 o CONJUNCT2))) THEN
  SUBGOAL_THEN `(w == u) (mod q)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `w:num`; `u:num`]
      MLRPD_ROOT_POW_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    USE_THEN "act" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLRPD_ROOT_POW_DIVIDES THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w == 1) (mod l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `q * l:num`; `q:num`; `v:A->bool`; `m:A->bool`;
      `ga:A->A`; `w:num`; `l:num`] MLRPD_INERTIA_EXPONENT_AWAY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "act" ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w == u) (mod (q * l))` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!q l w u:num.
        coprime(q,l) /\ (u == 1) (mod l) /\ (w == 1) (mod l) /\
        (w == u) (mod q)
        ==> (w == u) (mod (q * l))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLRPD_UNIT_CLASS THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!w u n:num. coprime(w,n) /\ (w == u) (mod n) ==> coprime(u,n)`) THEN
    EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    USE_THEN "act" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC MLRPD_ROOT_POW_EQ THEN EXISTS_TAC `q * l:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element at a prime q raises the roots of unity of order q l,  *)
(* l prime to q, to a power w with w = q modulo l.                           *)
(* ------------------------------------------------------------------------- *)

let MLRPD_FROBENIUS_EXPONENT = prove
 (`!(k:A ring) q l v m f.
        qbar_setting k /\ prime q /\ ~(l = 0) /\ coprime(q,l) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ?w. (w == q) (mod l) /\
                &w rem &(q * l) IN
                group_carrier(unit_group(integer_mod_ring(q * l))) /\
                (!z. z IN ring_carrier k /\ ring_pow k z (q * l) = ring_1 k
                     ==> f z = ring_pow k z w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPD_QBAR_FACTS) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q * l = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `l divides q * l` ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `~(q divides l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f IN group_carrier(galois_group (subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_FROBENIUS_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q * l:num`; `f:A->A`]
    MLRPD_CYCLOTOMIC_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `w:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act")))) THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; FIRST_ASSUM ACCEPT_TAC; USE_THEN "act" ACCEPT_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `w:num`; `q:num`]
    MLRPD_ROOT_POW_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  USE_THEN "act" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLRPD_ROOT_POW_DIVIDES THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `l:num`; `f:A->A`;
    `z:A`] MLRPD_FROBENIUS_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE GROUP H OF THE UNIT CLASSES AND THE SQUARE ROOTS AMONG THE DIAMONDS.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The group H = cohcarrier_tw_units p M vs (the unit classes whose order    *)
(* modulo every v of vs is prime to p), p an odd prime: a unit class whose   *)
(* square lies in H lies in H, and so does the class of a number that is 1   *)
(* modulo every v of vs.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLRPD_TW_UNITS_SQRT = prove
 (`!p M (vs:num->bool) z.
        prime p /\ ~(p = 2) /\ (!v. v IN vs ==> v divides M) /\
        z IN group_carrier(unit_group(integer_mod_ring M)) /\
        ring_mul (integer_mod_ring M) z z IN cohcarrier_tw_units p M vs
        ==> z IN cohcarrier_tw_units p M vs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM; INTEGER_MOD_RING] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
    is_forall(concl th) && not(can (find_term is_exists) (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[num_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  EXISTS_TAC `2 * c` THEN CONJ_TAC THENL
   [REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_MESON_TAC[DISTINCT_PRIME_COPRIME; PRIME_2];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_POW_POW; INT_POW_2] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b v m:int.
        (a == b) (mod m) /\ (a == &1) (mod v) /\ v divides m
        ==> (b == &1) (mod v)`) THEN
  MAP_EVERY EXISTS_TAC [`(((z:int) * z) rem &M) pow c`; `&M:int`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_CONG_POW THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let MLRPD_TW_UNITS_EXPONENT_ONE = prove
 (`!p M (vs:num->bool) w.
        (!v. v IN vs ==> v divides M) /\
        &w rem &M IN group_carrier(unit_group(integer_mod_ring M)) /\
        (!v. v IN vs ==> (w == 1) (mod v))
        ==> &w rem &M IN cohcarrier_tw_units p M vs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `1:num` THEN
  REWRITE_TAC[COPRIME_1; INT_POW_1] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b m v:int.
        (b == a) (mod m) /\ (a == &1) (mod v) /\ v divides m
        ==> (b == &1) (mod v)`) THEN
  MAP_EVERY EXISTS_TAC [`&w:int`; `&M:int`] THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL] THEN
  ASM_SIMP_TAC[GSYM num_congruent; GSYM num_divides]);;

(* ------------------------------------------------------------------------- *)
(* Let dia be a map of the unit classes modulo M into a ring tt that is      *)
(* multiplicative and 1 on H (the diamonds). For a unit class x the element  *)
(* dia d of a class d with d d x in H does not depend on d: if d' is         *)
(* another one, the square of d d' x is the product of d d x and d' d' x,    *)
(* so d d' x lies in H, and dia d' is the inverse of dia d * dia x as        *)
(* dia d is.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLRPD_DIAMOND_ROOT_UNIQUE = prove
 (`!(tt:B ring) (dia:int->B) p M (vs:num->bool) x d d'.
        prime p /\ ~(p = 2) /\ (!v. v IN vs ==> v divides M) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> dia d IN ring_carrier tt) /\
        (!d d'. d IN group_carrier(unit_group(integer_mod_ring M)) /\
                d' IN group_carrier(unit_group(integer_mod_ring M))
                ==> dia (ring_mul (integer_mod_ring M) d d') =
                    ring_mul tt (dia d) (dia d')) /\
        (!d. d IN cohcarrier_tw_units p M vs ==> dia d = ring_1 tt) /\
        x IN group_carrier(unit_group(integer_mod_ring M)) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        d' IN group_carrier(unit_group(integer_mod_ring M)) /\
        ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x
        IN cohcarrier_tw_units p M vs /\
        ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d' d') x
        IN cohcarrier_tw_units p M vs
        ==> dia d = dia d'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "tri")
       STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p M vs subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier(unit_group(integer_mod_ring M)) /\
          b IN group_carrier(unit_group(integer_mod_ring M))
          ==> ring_mul (integer_mod_ring M) a b IN
              group_carrier(unit_group(integer_mod_ring M))`
  (LABEL_TAC "um") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `a:int`; `b:int`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(unit_group(integer_mod_ring M))
        ==> a IN ring_carrier(integer_mod_ring M)`
  (LABEL_TAC "uc") THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M) d d' IN
    group_carrier(unit_group(integer_mod_ring M)) /\
    ring_mul (integer_mod_ring M) d d IN
    group_carrier(unit_group(integer_mod_ring M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d') x
    IN cohcarrier_tw_units p M vs`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_TW_UNITS_SQRT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring M)
       (ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d') x)
       (ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d') x)
      =
      ring_mul (integer_mod_ring M)
       (ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x)
       (ring_mul (integer_mod_ring M)
         (ring_mul (integer_mod_ring M) d' d') x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!(r:A ring) a b x.
          a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier r
          ==> ring_mul r (ring_mul r (ring_mul r a b) x)
                         (ring_mul r (ring_mul r a b) x) =
              ring_mul r (ring_mul r (ring_mul r a a) x)
                         (ring_mul r (ring_mul r b b) x)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`unit_group(integer_mod_ring M)`; `cohcarrier_tw_units p M vs`;
      `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x`;
      `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d' d')
         x`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "tri" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME
     `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d') x
      IN cohcarrier_tw_units p M vs`)) THEN
    MP_TAC(MATCH_MP th (ASSUME
     `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x
      IN cohcarrier_tw_units p M vs`))) THEN
  USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`tt:B ring`; `(dia:int->B) d`; `(dia:int->B) d'`; `(dia:int->B) x`]
   (RING_RULE
     `!r (a:B) a' b.
        a IN ring_carrier r /\ a' IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r (ring_mul r a a) b = ring_1 r /\
        ring_mul r (ring_mul r a a') b = ring_1 r
        ==> a = a'`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist character. With dia as above, p an odd prime and every v of vs  *)
(* dividing M, there is a homomorphism be of the unit classes modulo M into  *)
(* the units of tt, with values among the dia c and trivial on H, such that  *)
(* be x = dia (d x) is the inverse of dia d for EVERY class d with d d x in  *)
(* H (be x is the square root of dia x that is 1 modulo H). It is            *)
(* be x = dia (ds x * x) for a choice ds x of such a class.                  *)
(* ------------------------------------------------------------------------- *)

let MLRPD_TWIST_CHARACTER = prove
 (`!(tt:B ring) (dia:int->B) p M (vs:num->bool).
        prime p /\ ~(p = 2) /\ ~(M = 0) /\ (!v. v IN vs ==> v divides M) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> dia d IN ring_carrier tt) /\
        (!d d'. d IN group_carrier(unit_group(integer_mod_ring M)) /\
                d' IN group_carrier(unit_group(integer_mod_ring M))
                ==> dia (ring_mul (integer_mod_ring M) d d') =
                    ring_mul tt (dia d) (dia d')) /\
        (!d. d IN cohcarrier_tw_units p M vs ==> dia d = ring_1 tt)
        ==> ?be:int->B.
              group_homomorphism
               (unit_group(integer_mod_ring M),unit_group tt) be /\
              (!x. x IN group_carrier(unit_group(integer_mod_ring M))
                   ==> ?c. c IN
                           group_carrier(unit_group(integer_mod_ring M)) /\
                           be x = dia c) /\
              (!x. x IN cohcarrier_tw_units p M vs ==> be x = ring_1 tt) /\
              (!x d. x IN group_carrier(unit_group(integer_mod_ring M)) /\
                     d IN group_carrier(unit_group(integer_mod_ring M)) /\
                     ring_mul (integer_mod_ring M)
                       (ring_mul (integer_mod_ring M) d d) x
                     IN cohcarrier_tw_units p M vs
                     ==> be x = dia (ring_mul (integer_mod_ring M) d x) /\
                         ring_mul tt (dia d) (be x) = ring_1 tt)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
       (LABEL_TAC "tri"))))))) THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p M vs subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier(unit_group(integer_mod_ring M)) /\
          b IN group_carrier(unit_group(integer_mod_ring M))
          ==> ring_mul (integer_mod_ring M) a b IN
              group_carrier(unit_group(integer_mod_ring M))`
  (LABEL_TAC "um") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `a:int`; `b:int`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(unit_group(integer_mod_ring M))
         ==> a IN ring_carrier(integer_mod_ring M)) /\
    (!a. a IN cohcarrier_tw_units p M vs
         ==> a IN group_carrier(unit_group(integer_mod_ring M)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "uc") (LABEL_TAC "hu")) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1(integer_mod_ring M) IN
    group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `unit_group(integer_mod_ring M)` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 UNIT_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x d d'. x IN group_carrier(unit_group(integer_mod_ring M)) /\
             d IN group_carrier(unit_group(integer_mod_ring M)) /\
             d' IN group_carrier(unit_group(integer_mod_ring M)) /\
             ring_mul (integer_mod_ring M)
               (ring_mul (integer_mod_ring M) d d) x
             IN cohcarrier_tw_units p M vs /\
             ring_mul (integer_mod_ring M)
               (ring_mul (integer_mod_ring M) d' d') x
             IN cohcarrier_tw_units p M vs
             ==> (dia:int->B) d = dia d'`
  (LABEL_TAC "uq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLRPD_DIAMOND_ROOT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`tt:B ring`; `p:num`; `M:num`; `vs:num->bool`; `x:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ds. !x. x IN group_carrier(unit_group(integer_mod_ring M))
             ==> ds x IN group_carrier(unit_group(integer_mod_ring M)) /\
                 ring_mul (integer_mod_ring M)
                   (ring_mul (integer_mod_ring M) (ds x) (ds x)) x
                 IN cohcarrier_tw_units p M vs`
  (X_CHOOSE_THEN `ds:int->int` (LABEL_TAC "ds")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLREP_TWIST_CLASS_EXISTS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x d. x IN group_carrier(unit_group(integer_mod_ring M)) /\
          d IN group_carrier(unit_group(integer_mod_ring M)) /\
          ring_mul (integer_mod_ring M)
            (ring_mul (integer_mod_ring M) d d) x
          IN cohcarrier_tw_units p M vs
          ==> (dia:int->B)
                (ring_mul (integer_mod_ring M) ((ds:int->int) x) x) =
              dia (ring_mul (integer_mod_ring M) d x) /\
              ring_mul tt (dia d)
                (dia (ring_mul (integer_mod_ring M) (ds x) x)) = ring_1 tt`
  (LABEL_TAC "k4") THENL
   [MAP_EVERY X_GEN_TAC [`x:int`; `d:int`] THEN STRIP_TAC THEN
    USE_THEN "ds" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `(dia:int->B) ((ds:int->int) x) = dia d` ASSUME_TAC THENL
     [USE_THEN "uq" MATCH_MP_TAC THEN EXISTS_TAC `x:int` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring M) d x IN
      group_carrier(unit_group(integer_mod_ring M))`
    ASSUME_TAC THENL
     [USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]);
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mul" (fun th -> MP_TAC(SPECL
     [`d:int`; `ring_mul (integer_mod_ring M) d x`] th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "tri" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring M) d (ring_mul (integer_mod_ring M) d x) =
      ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. (dia:int->B) (ring_mul (integer_mod_ring M) ((ds:int->int) x) x)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b /\ c /\ d) /\ a ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_mul (integer_mod_ring M) ((ds:int->int) x) x` THEN
      REWRITE_TAC[] THEN USE_THEN "um" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "ds" (MP_TAC o SPEC `x:int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN group_carrier(unit_group(integer_mod_ring M))`
      ASSUME_TAC THENL
       [USE_THEN "hu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "k4" (MP_TAC o SPECL
       [`x:int`; `ring_1(integer_mod_ring M)`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN
       `ring_mul (integer_mod_ring M) (ring_1(integer_mod_ring M)) x = x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_LID THEN USE_THEN "uc" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "tri" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "k4" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    USE_THEN "ds" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "k4" (MP_TAC o SPECL [`x:int`; `(ds:int->int) x`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`tt:B ring`; `(dia:int->B) ((ds:int->int) x)`;
      `(dia:int->B) (ring_mul (integer_mod_ring M) ((ds:int->int) x) x)`]
     MLRPD_RING_UNIT_OF_MUL_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "um" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  USE_THEN "ds" (MP_TAC o SPEC `x:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "ds" (MP_TAC o SPEC `y:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M) x y IN
    group_carrier(unit_group(integer_mod_ring M)) /\
    ring_mul (integer_mod_ring M) ((ds:int->int) x) (ds y) IN
    group_carrier(unit_group(integer_mod_ring M)) /\
    ring_mul (integer_mod_ring M) (ds x) x IN
    group_carrier(unit_group(integer_mod_ring M)) /\
    ring_mul (integer_mod_ring M) (ds y) y IN
    group_carrier(unit_group(integer_mod_ring M))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "k4" (MP_TAC o SPECL
   [`ring_mul (integer_mod_ring M) x y`;
    `ring_mul (integer_mod_ring M) ((ds:int->int) x) (ds y)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring M)
       (ring_mul (integer_mod_ring M)
         (ring_mul (integer_mod_ring M) ((ds:int->int) x) (ds y))
         (ring_mul (integer_mod_ring M) (ds x) (ds y)))
       (ring_mul (integer_mod_ring M) x y) =
      ring_mul (integer_mod_ring M)
       (ring_mul (integer_mod_ring M)
         (ring_mul (integer_mod_ring M) (ds x) (ds x)) x)
       (ring_mul (integer_mod_ring M)
         (ring_mul (integer_mod_ring M) (ds y) (ds y)) y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!(r:A ring) a b x y.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_mul r (ring_mul r (ring_mul r a b) (ring_mul r a b))
                         (ring_mul r x y) =
              ring_mul r (ring_mul r (ring_mul r a a) x)
                         (ring_mul r (ring_mul r b b) y)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`unit_group(integer_mod_ring M)`; `cohcarrier_tw_units p M vs`;
      `ring_mul (integer_mod_ring M)
        (ring_mul (integer_mod_ring M) ((ds:int->int) x) (ds x)) x`;
      `ring_mul (integer_mod_ring M)
        (ring_mul (integer_mod_ring M) ((ds:int->int) y) (ds y)) y`]
     IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M)
     (ring_mul (integer_mod_ring M) ((ds:int->int) x) (ds y))
     (ring_mul (integer_mod_ring M) x y) =
    ring_mul (integer_mod_ring M)
     (ring_mul (integer_mod_ring M) (ds x) x)
     (ring_mul (integer_mod_ring M) (ds y) y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a b x y.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r x y) =
            ring_mul r (ring_mul r a x) (ring_mul r b y)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE LEVEL OF A TAYLOR-WILES SET.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A prime v of Tp (dividing N exactly once) or of Q (not dividing N)        *)
(* divides the level L = cohcarrier_tw_level N Q exactly once: L = v * l     *)
(* with l prime to v, and l = L DIV v.                                       *)
(* ------------------------------------------------------------------------- *)

let MLRPD_LEVEL_FACTOR = prove
 (`!N (Tp:num->bool) (Q:num->bool).
        ~(N = 0) /\
        (!v. v IN Tp ==> prime v /\ v divides N /\ ~(v * v divides N)) /\
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q divides N))
        ==> !v. v IN Tp UNION Q
                ==> prime v /\
                    ?l. ~(l = 0) /\ coprime(v,l) /\
                        cohcarrier_tw_level N Q = v * l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:num` THEN
  REWRITE_TAC[IN_UNION; cohcarrier_tw_level] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `prime v /\ v divides N /\ ~(v * v divides N)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    EXISTS_TAC `a * nproduct Q (I:num->num)` THEN REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0; I_THM] THEN
      ASM_MESON_TAC[PRIME_0];
      REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ; NUMBER_RULE
         `!v a:num. v divides a ==> v * v divides v * a`];
        ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN
        ASM_MESON_TAC[DISTINCT_PRIME_COPRIME; NUMBER_RULE
         `!v a:num. v divides v * a`]];
      REWRITE_TAC[MULT_ASSOC]];
    SUBGOAL_THEN `prime v /\ ~(v divides N)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `N * nproduct (Q DELETE v) (I:num->num)` THEN
    MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0; FINITE_DELETE; I_THM;
                   IN_DELETE] THEN
      ASM_MESON_TAC[PRIME_0];
      REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ];
        ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_DELETE; I_THM;
                     IN_DELETE] THEN
        ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]];
      REWRITE_TAC[MULT_AC]]]);;

let MLRPD_LEVEL_EXACT = prove
 (`!N (Tp:num->bool) (Q:num->bool).
        ~(N = 0) /\
        (!v. v IN Tp ==> prime v /\ v divides N /\ ~(v * v divides N)) /\
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q divides N))
        ==> !v. v IN Tp UNION Q
                ==> prime v /\
                    ~(cohcarrier_tw_level N Q DIV v = 0) /\
                    coprime(v,cohcarrier_tw_level N Q DIV v) /\
                    v * (cohcarrier_tw_level N Q DIV v) =
                    cohcarrier_tw_level N Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MLRPD_LEVEL_FACTOR) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `v:num` THEN
  ASM_CASES_TAC `(v:num) IN Tp UNION Q` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v * l) DIV v = l` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE STATEMENT: NOTATION.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The clauses on a representation rho over a ring rg of operators, built    *)
(* from the pieces of text of FLT/ml_aut_repchi_ring.ml (an arbitrary        *)
(* set Tp; under the flag mlrep_abstract of that file the Hecke ring and     *)
(* the operators are the variables tt, hop, hco). TRACES: the twisted        *)
(* traces <d> T_l (d d l in H) and the determinant l at Frobenius elements;  *)
(* the hypotheses on an inertia element sg at a prime q of a set qs (it      *)
(* raises the q-th roots of unity to the power u, u = 1 modulo L DIV q);     *)
(* REL1, REL2: the relations of the twisted representation; R2U, R2PU: the   *)
(* relations of the untwisted one; UNIP, UNRAM; the clauses of the twisted   *)
(* representation over the trace ring for a residue map pT, and those of     *)
(* the untwisted representation rhu over the Hecke ring for a residue map    *)
(* pF, with the tie rho s = <e> rhu s.                                       *)
(* ------------------------------------------------------------------------- *)

let mlrpd_tw_side d l = d ^ " IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 d d (mlrep_cl l) ^ " IN " ^ mlrep_hq true;;

let mlrpd_traces rg rho =
  "(!l v m f d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
  ") /\\ valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlrep_q0 ^
  " I (v,m) l f /\\ " ^ mlrpd_tw_side "d" "l" ^
  " ==> ring_matrix_trace " ^ rg ^ " (" ^ rho ^ " f) = ring_mul " ^ rg ^
  " " ^ mlrep_hop true "INR d" ^ " " ^ mlrep_hop true "INL l" ^
  " /\\ ring_matrix_det " ^ rg ^ " (" ^ rho ^ " f) = ring_of_num " ^ rg ^
  " l)";;

let mlrpd_inertia_core qs =
  "q IN " ^ qs ^ " /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "sg IN group_carrier(inertia_group " ^ mlrep_q0 ^
  " I (subring_generated qb v) m) /\\ " ^
  "(u == 1) (mod (" ^ mlrep_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> sg z = ring_pow qb z u)";;

let mlrpd_inertia_side qs =
  mlrpd_inertia_core qs ^ " /\\ d IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "d" "d" (mlrep_cl "u") ^ " IN " ^ mlrep_hq true;;

let mlrpd_minus rg m s =
  "(ring_matrix_add " ^ rg ^ " (" ^ m ^ ") (ring_matrix_scalar " ^ rg ^
  " (ring_neg " ^ rg ^ " " ^ s ^ ")))";;

let mlrpd_zero rg = "ring_matrix_scalar " ^ rg ^ " (ring_0 " ^ rg ^ ")";;

let mlrpd_rel1 rg rho =
  "(!q v m sg u d. " ^ mlrpd_inertia_side (mlrep_vq true) ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrpd_minus rg (rho ^ " sg") (mlrep_hop true "INR d") ^ " " ^
  mlrpd_minus rg (rho ^ " sg")
    (mlrep_hop true ("INR " ^ mlrep_m2 "d" (mlrep_cl "u"))) ^
  " = " ^ mlrpd_zero rg ^ ")";;

let mlrpd_rel2 rg rho =
  "(!q v m fq sg u d w e. " ^ mlrpd_inertia_side "Q" ^ " /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) q fq /\\ " ^
  "(w == q) (mod (" ^ mlrep_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> fq z = ring_pow qb z w) /\\ e IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "e" "e" (mlrep_cl "w") ^ " IN " ^ mlrep_hq true ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrpd_minus rg (rho ^ " fq")
    ("(ring_mul " ^ rg ^ " " ^ mlrep_hop true "INR e" ^ " " ^
     mlrep_hop true "INL q" ^ ")") ^ " " ^
  mlrpd_minus rg (rho ^ " sg")
    (mlrep_hop true ("INR " ^ mlrep_m2 "d" (mlrep_cl "u"))) ^
  " = " ^ mlrpd_zero rg ^ ")";;

let mlrpd_r2u rg rho =
  "(!q v m sg u. " ^ mlrpd_inertia_core (mlrep_vq true) ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrpd_minus rg (rho ^ " sg") ("(ring_1 " ^ rg ^ ")") ^ " " ^
  mlrpd_minus rg (rho ^ " sg") (mlrep_hop true ("INR " ^ mlrep_cl "u")) ^
  " = " ^ mlrpd_zero rg ^ ")";;

let mlrpd_r2pu rg rho =
  "(!q v m fq sg u. " ^ mlrpd_inertia_core "Q" ^ " /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) q fq" ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrpd_minus rg (rho ^ " fq") (mlrep_hop true "INL q") ^ " " ^
  mlrpd_minus rg (rho ^ " sg") (mlrep_hop true ("INR " ^ mlrep_cl "u")) ^
  " = " ^ mlrpd_zero rg ^ ")";;

let mlrpd_unip rg rho =
  "(!q. prime q /\\ q divides N /\\ ~(q EXP 2 divides N) /\\ ~(q = p)" ^
  " /\\ ~(q IN Tp)" ^
  " ==> galois_rep_unipotent_on_inertia_at " ^ mlrep_q0 ^ " I " ^ rg ^ " " ^
  rho ^ " q)";;

let mlrpd_unram rg rho = "(!l. prime l /\\ ~(l divides " ^ mlrep_lv ^
  ") /\\ ~(l = p) ==> galois_rep_unramified_at " ^ mlrep_q0 ^
  " I (general_linear_group " ^ rg ^ ") " ^ rho ^ " l)";;

let mlrpd_rep_body () =
  let tr = mlrep_tr true in
  "galois_rep_adic " ^ mlrep_q0 ^ " I " ^ tr ^ " (ring_kernel (" ^ tr ^
  ",k) pT) rho /\\ " ^
  "(!s. s IN group_carrier " ^ mlrep_gq ^
  " ==> ring_matrix_map pT (rho s) = rb s) /\\ " ^
  mlrpd_traces tr "rho" ^ " /\\ " ^
  mlrpd_unram tr "rho" ^ " /\\ " ^
  "galois_rep_det_cyclotomic " ^ mlrep_q0 ^ " I " ^ tr ^
  " (ring_kernel (" ^ tr ^ ",k) pT) rho p /\\ " ^
  mlrpd_unip tr "rho" ^ " /\\ " ^
  mlrpd_rel1 tr "rho" ^ " /\\ " ^
  mlrpd_rel2 tr "rho";;

let mlrpd_untw () =
  let tt = mlrep_tt true in
  "galois_rep_adic " ^ mlrep_q0 ^ " I " ^ tt ^ " (ring_kernel (" ^ tt ^
  ",k) pF) rhu /\\ " ^
  "(!s. s IN group_carrier " ^ mlrep_gq ^
  " ==> ring_matrix_map pF (rhu s) = rb s) /\\ " ^
  "(!l (v:A->bool) (m:A->bool) (f:A->A). prime l /\\ ~(l IN sp) /\\ " ^
  "~(l divides " ^ mlrep_lv ^ " * p) /\\ valuation_lies_over qb (v,m) l /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) l f " ^
  "==> ring_matrix_trace " ^ tt ^ " (rhu f) = " ^ mlrep_hop true "INL l" ^
  " /\\ ring_matrix_det " ^ tt ^ " (rhu f) = ring_mul " ^ tt ^
  " (ring_of_num " ^ tt ^ " l) " ^ mlrep_hop true ("INR " ^ mlrep_cl "l") ^
  ") /\\ " ^
  mlrpd_unram tt "rhu" ^ " /\\ " ^
  mlrpd_r2u tt "rhu" ^ " /\\ " ^ mlrpd_r2pu tt "rhu" ^ " /\\ " ^
  mlrpd_unip tt "rhu" ^ " /\\ " ^
  "(!s w e. s IN group_carrier " ^ mlrep_gq ^ " /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z " ^ mlrep_lv ^
  " = ring_1 qb ==> s z = ring_pow qb z w) /\\ e IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "e" "e" (mlrep_cl "w") ^ " IN " ^ mlrep_hq true ^
  " ==> rho s = ring_matrix_mul " ^ tt ^ " (ring_matrix_scalar " ^ tt ^
  " " ^ mlrep_hop true "INR e" ^ ") (rhu s))";;

(* The statement: for EVERY representation rho over the trace ring with the *)
(* clauses above there is the untwisted representation rhu.                 *)
let mlrpd_untwist_text () =
  "!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> " ^
  "!pT pF. " ^ mlrep_pt_hyps true ^ " /\\ " ^ mlrep_pf_hyps true ^ " ==> " ^
  "!rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrpd_rep_body () ^ " ==> " ^
  "?rhu:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrpd_untw ();;

(* The same with the Hecke ring and the operators as the variables tt,      *)
(* hop, hco, and the conclusion of MLREP_RING as a hypothesis.              *)
let mlrpd_core_text () =
  "!" ^ mlrep_binders true ^ " (tt:" ^ mlrep_e ^ " ring) (hop:num+int->" ^
  mlrep_e ^ ") (hco:R->" ^ mlrep_e ^ ") (pT:" ^ mlrep_e ^ "->K) (pF:" ^
  mlrep_e ^ "->K) (rho:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
  "(" ^ mlrep_setting true ^ ") /\\ (" ^ mlrep_ring_concl () ^ ") /\\ (" ^
  mlrep_pt_hyps true ^ ") /\\ (" ^ mlrep_pf_hyps true ^ ") /\\ (" ^
  mlrpd_rep_body () ^ ") ==> ?rhu:(A->A)->" ^ mlrep_e ^ "^2^2. " ^
  mlrpd_untw ();;

(* A term parsed under the flag mlrep_abstract (f builds its text), the     *)
(* variables tt, hop, hco, and the way back: a theorem in these variables   *)
(* made a theorem on the Hecke ring and operators.                          *)
let mlrpd_abs_tm (f:unit->string) =
  mlrep_abstract := true;
  let s = try f() with e -> (mlrep_abstract := false; raise e) in
  mlrep_abstract := false; mlrep_parse s;;
let mlrpd_tt_v = mlrpd_abs_tm (fun () -> mlrep_tt true)
and mlrpd_hop_v =
  rator(mlrpd_abs_tm (fun () -> mlrep_hop true "(t:num+int)"))
and mlrpd_hco_v = rator(mlrpd_abs_tm (fun () -> mlrep_hco true "(c:R)"));;
let MLRPD_CONC th =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (INST [mlrep_parse (mlrep_tt true),mlrpd_tt_v;
          mlrep_parse ("(\\t. " ^ mlrep_hop true "t" ^ ")"),mlrpd_hop_v;
          mlrep_parse ("(\\c. " ^ mlrep_hco true "c" ^ ")"),mlrpd_hco_v] th);;

(* ========================================================================= *)
(* THE SETTING: THE FACTS USED BY THE UNTWISTING.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Under the setting: p is an odd prime, qb an algebraic closure of the      *)
(* rationals, the level L is not 0, the primes of Tp UNION Q divide it       *)
(* exactly once, H is a subgroup of the unit classes, the system th is 1 on  *)
(* the diamonds, the primes of Q do not divide N, and the generators of the  *)
(* trace ring are generators of the module.                                  *)
(* ------------------------------------------------------------------------- *)

let MLRPD_SETTING_FACTS = prove
 (mlrep_parse
   ("!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> " ^
    "prime p /\\ ~(p = 2) /\\ qbar_setting qb /\\ " ^
    "~(" ^ mlrep_lv ^ " = 0) /\\ " ^
    "(!v. v IN Tp UNION Q ==> v divides " ^ mlrep_lv ^ ") /\\ " ^
    mlrep_hq true ^ " subgroup_of unit_group(integer_mod_ring " ^
    mlrep_lv ^ ") /\\ " ^
    "(!d. " ^ mlrep_th ^ " (INR d) = ring_1 k) /\\ " ^
    "(!v. v IN Tp UNION Q ==> prime v /\\ ~(" ^ mlrep_lv ^
    " DIV v = 0) /\\ coprime(v," ^ mlrep_lv ^ " DIV v) /\\ v * (" ^
    mlrep_lv ^ " DIV v) = " ^ mlrep_lv ^ ") /\\ " ^
    "(!q. q IN Q ==> ~(q divides N)) /\\ " ^
    mlrep_gs ^ " SUBSET cohcarrier_gens " ^ mlrep_lv ^ " sp"),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP MLREP_SETTING_BASIC th) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP MLREP_GS_SUBSET th))) THEN
  SUBGOAL_THEN
   `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q /\ ~(q divides N))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tw_set]) THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `q:num` THEN
    ASM_CASES_TAC `(q:num) IN Q` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[DIVIDES_RMUL]
     `!(P:num->bool) N p q.
        (!l. prime l /\ l divides N * p ==> P l) /\ prime q /\ ~P q
        ==> ~(q divides N)`) THEN
    EXISTS_TAC
     `\l. ideal_generated
           (ring_of_integers (subfield_generated (qb:A ring) {}))
           {ring_of_num qb l} IN (Sg:(A->bool)->bool)` THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[MLREP_TW_THETA] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MLRPD_LEVEL_EXACT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE UNTWISTING: THE ALGEBRA OF THE CLAUSES.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If d d x lies in a subgroup H of the unit classes modulo M, d a unit      *)
(* class and x a class, then x is a unit class.                              *)
(* ------------------------------------------------------------------------- *)

let MLRPD_UNIT_CLASS_OF_ROOT = prove
 (`!M (H:int->bool) d x.
        H subgroup_of unit_group(integer_mod_ring M) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        x IN ring_carrier(integer_mod_ring M) /\
        ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x
        IN H
        ==> x IN group_carrier(unit_group(integer_mod_ring M))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d IN ring_carrier(integer_mod_ring M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_unit")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* In a ring: if a c = 1 and a a b = 1 then c a = 1 and c c = b.             *)
(* ------------------------------------------------------------------------- *)

let MLRPD_ROOT_SQUARE = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_mul r a c = ring_1 r /\
        ring_mul r (ring_mul r a a) b = ring_1 r
        ==> ring_mul r c a = ring_1 r /\ ring_mul r c c = b`,
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* A scalar multiple c m of a matrix by a scalar that a ring homomorphism f  *)
(* carries to 1 has the image of m.                                          *)
(* ------------------------------------------------------------------------- *)

let MLRPD_MATRIX_MAP_SCALAR_MUL_1 = prove
 (`!(r:A ring) (r':B ring) (f:A->B) c (m:A^N^N).
        ring_homomorphism (r,r') f /\ c IN ring_carrier r /\
        f c = ring_1 r' /\ ring_matrix r m
        ==> ring_matrix_map f
              (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_matrix_map f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`;
                 `ring_matrix_scalar r c:A^N^N`; `m:A^N^N`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
  MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of the untwisted matrix c m (rank 2): if a c = 1,   *)
(* a a b = 1, the trace of m is a t and its determinant n, then c m has      *)
(* trace t and determinant n b.                                              *)
(* ------------------------------------------------------------------------- *)

let MLRPD_TWIST_TRACE_DET = prove
 (`!(r:A ring) a b c t n (m:A^2^2).
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        t IN ring_carrier r /\ n IN ring_carrier r /\ ring_matrix r m /\
        ring_mul r a c = ring_1 r /\
        ring_mul r (ring_mul r a a) b = ring_1 r /\
        ring_matrix_trace r m = ring_mul r a t /\ ring_matrix_det r m = n
        ==> ring_matrix_trace r
              (ring_matrix_mul r (ring_matrix_scalar r c) m) = t /\
            ring_matrix_det r
              (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_mul r n b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (a:A) c t.
        a IN ring_carrier r /\ c IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r a c = ring_1 r
        ==> ring_mul r c (ring_mul r a t) = t`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(RING_RULE
     `!r (a:A) b c n.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        n IN ring_carrier r /\ ring_mul r a c = ring_1 r /\
        ring_mul r (ring_mul r a a) b = ring_1 r
        ==> ring_mul r (ring_pow r c 2) n = ring_mul r n b`) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A relation (x - a) (y - b) = 0 between matrices over the subring          *)
(* generated by a set s gives the relation (c x - c a) (c' y - c' b) = 0     *)
(* over the whole ring, for scalars c, c' of the ring.                       *)
(* ------------------------------------------------------------------------- *)

let MLRPD_UNTWIST_RELATION = prove
 (`!(r:A ring) s c c' a b (x:A^N^N) (y:A^N^N).
        a IN ring_carrier(subring_generated r s) /\
        b IN ring_carrier(subring_generated r s) /\
        ring_matrix (subring_generated r s) x /\
        ring_matrix (subring_generated r s) y /\
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_matrix_mul (subring_generated r s)
          (ring_matrix_add (subring_generated r s) x
            (ring_matrix_scalar (subring_generated r s)
              (ring_neg (subring_generated r s) a)))
          (ring_matrix_add (subring_generated r s) y
            (ring_matrix_scalar (subring_generated r s)
              (ring_neg (subring_generated r s) b))) =
        ring_matrix_scalar (subring_generated r s)
          (ring_0 (subring_generated r s))
        ==> ring_matrix_mul r
              (ring_matrix_add r
                (ring_matrix_mul r (ring_matrix_scalar r c) x)
                (ring_matrix_scalar r (ring_neg r (ring_mul r c a))))
              (ring_matrix_add r
                (ring_matrix_mul r (ring_matrix_scalar r c') y)
                (ring_matrix_scalar r (ring_neg r (ring_mul r c' b)))) =
            ring_matrix_scalar r (ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (x:A^N^N) /\ ring_matrix r (y:A^N^N)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `x:A^N^N`; `y:A^N^N`]
      MLRPD_MATRIX_SUBRING) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `y:A^N^N`; `x:A^N^N`]
      MLRPD_MATRIX_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MLRPD_MATRIX_RELATION_TWIST THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix (subring_generated r s)
     (ring_matrix_add (subring_generated r s) (x:A^N^N)
       (ring_matrix_scalar (subring_generated r s)
         (ring_neg (subring_generated r s) a))) /\
    ring_matrix (subring_generated r s)
     (ring_matrix_add (subring_generated r s) (y:A^N^N)
       (ring_matrix_scalar (subring_generated r s)
         (ring_neg (subring_generated r s) b)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP MLRPD_MATRIX_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MLRPD_MATRIX_OPS_SUBRING; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Membership in the set gs of the generators of the trace ring.             *)
(* ------------------------------------------------------------------------- *)

let MLRPD_IN_GS = prove
 (mlrep_parse
   ("(!d. INR d IN " ^ mlrep_gs ^ " <=> d IN " ^ mlrep_un ^ ") /\\ " ^
    "(!l. INL l IN " ^ mlrep_gs ^ " <=> " ^
    "prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
    ") \\/ l IN Q)"),
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; injectivity "sum";
              distinctness "sum"; GSYM(distinctness "sum")] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic polynomial of a matrix over the subring generated by   *)
(* a set is its characteristic polynomial over the whole ring.               *)
(* ------------------------------------------------------------------------- *)

let MLRPD_MATRIX_CHARPOLY_SUBRING = prove
 (`!(r:A ring) s (m:A^N^N).
        ring_matrix (subring_generated r s) m
        ==> ring_matrix_charpoly (subring_generated r s) m =
            ring_matrix_charpoly r m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated (r:A ring) s,r) (\x. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`;
                 `m:A^N^N`] RING_MATRIX_CHARPOLY_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_ID; o_DEF; ETA_AX] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* THE UNTWISTING WITH THE PORT'S HECKE RING AND THE OPERATORS AS VARIABLES. *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The terms of the proof: the trace ring and its generating set, the level, *)
(* the group H, the set Tp UNION Q, the prime field, the variables, the      *)
(* kernels of the residue maps, the character e = \ga. be (chi ga) (chi the  *)
(* cyclotomic character modulo the level, be the twist character) and the    *)
(* untwisted representation \ga. e ga * rho ga.                              *)
(* ------------------------------------------------------------------------- *)

let mlrpd_tr_tm = mlrpd_abs_tm (fun () -> mlrep_tr true)
and mlrpd_lv_tm = mlrep_parse mlrep_lv
and mlrpd_h_tm = mlrep_parse (mlrep_hq true)
and mlrpd_vq_tm = mlrep_parse "(Tp:num->bool) UNION Q"
and mlrpd_k0_tm = mlrep_parse "subfield_generated (qb:A ring) {}"
and mlrpd_ug_tm = mlrep_parse ("unit_group(integer_mod_ring " ^ mlrep_lv ^
                               ")")
and mlrpd_pT_v = mlrep_parse ("(pT:" ^ mlrep_e ^ "->K)")
and mlrpd_pF_v = mlrep_parse ("(pF:" ^ mlrep_e ^ "->K)")
and mlrpd_rho_v = mlrep_parse ("(rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
and mlrpd_be_v = mlrep_parse ("(be:int->" ^ mlrep_e ^ ")");;
let mlrpd_gen_tm = rand mlrpd_tr_tm;;
let mlrpd_dia_tm = mlrpd_abs_tm (fun () ->
  "(\\d. " ^ mlrep_hop true "INR (d:int)" ^ ")");;
let mlrpd_kerT_tm = mlrpd_abs_tm (fun () ->
  "ring_kernel (" ^ mlrep_tr true ^ ",(k:K ring)) (pT:" ^ mlrep_e ^ "->K)")
and mlrpd_kerF_tm = mlrpd_abs_tm (fun () ->
  "ring_kernel (" ^ mlrep_tt true ^ ",(k:K ring)) (pF:" ^ mlrep_e ^ "->K)");;
let mlrpd_chi s =
  "(cyclotomic_character (qb:A ring) " ^ mlrep_lv ^ " " ^ s ^ ")";;
let mlrpd_be s = "((be:int->" ^ mlrep_e ^ ") " ^ mlrpd_chi s ^ ")";;
let mlrpd_e_tm = mlrep_parse ("(\\ga. " ^ mlrpd_be "ga" ^ ")");;
let mlrpd_rhu_tm = mlrpd_abs_tm (fun () ->
  "(\\ga. ring_matrix_mul " ^ mlrep_tt true ^ " (ring_matrix_scalar " ^
  mlrep_tt true ^ " " ^ mlrpd_be "ga" ^ ") ((rho:(A->A)->" ^ mlrep_e ^
  "^2^2) ga))");;
(* hop applied to the text s; be (chi s) and rho s for a variable s of the  *)
(* Galois group; s IN the Galois group; the scalar matrix of the text s.    *)
let mlrpd_hp s = mlrpd_abs_tm (fun () -> mlrep_hop true s);;
let mlrpd_bechi s = mlrep_parse (mlrpd_be ("(" ^ s ^ ":A->A)"));;
let mlrpd_rho s = mk_comb(mlrpd_rho_v,mk_var(s,`:A->A`));;
let mlrpd_gq s =
  mlrep_parse ("(" ^ s ^ ":A->A) IN group_carrier " ^ mlrep_gq);;
let mlrpd_sc (s:unit->string) = mlrpd_abs_tm (fun () ->
  "(ring_matrix_scalar " ^ mlrep_tt true ^ " " ^ s () ^ "):" ^ mlrep_e ^
  "^2^2");;
(* An equation tm proved by tac and used once to rewrite the goal (the     *)
(* rewriting may close the goal).                                           *)
let MLRPD_USE_EQ_TAC tm tac =
  SUBGOAL_THEN tm MP_TAC THENL
   [tac; DISCH_THEN(fun th -> REWRITE_TAC[th])];;

(* ------------------------------------------------------------------------- *)
(* The start of the proof. The hypotheses under labels: the facts of the     *)
(* setting (vdiv, hsub, th1, lev, qn, gsub), of the rings (g1, dm, dt), of   *)
(* the residue maps (rpt, ptc, ptt, rpf, pfc, pft), the clauses of rho       *)
(* (adic, res, rtr, unr, unp, rel1, rel2); then the carriers of the          *)
(* operators (car, gtr, dtr), the residue maps as homomorphisms that agree   *)
(* on the trace ring (hpt, hpf, peq, kin), rho adic over the Hecke ring      *)
(* (adt), the square of a diamond (dsq).                                     *)
(* ------------------------------------------------------------------------- *)

let MLRPD_CORE_START_TAC =
  let car_tm = mlrpd_abs_tm (fun () ->
    "!d. d IN " ^ mlrep_un ^ " ==> " ^ mlrep_hop true "INR d" ^
    " IN ring_carrier " ^ mlrep_tt true)
  and gtr_tm = mlrpd_abs_tm (fun () ->
    "!t. t IN " ^ mlrep_gs ^ " ==> " ^ mlrep_hop true "t" ^
    " IN ring_carrier " ^ mlrep_tr true ^ " /\\ " ^ mlrep_hop true "t" ^
    " IN ring_carrier " ^ mlrep_tt true)
  and dtr_tm = mlrpd_abs_tm (fun () ->
    "!d. d IN " ^ mlrep_un ^ " ==> " ^ mlrep_hop true "INR d" ^
    " IN ring_carrier " ^ mlrep_tr true)
  and hom_tm = mlrpd_abs_tm (fun () ->
    "ring_homomorphism (" ^ mlrep_tr true ^ ",(k:K ring)) (pT:" ^ mlrep_e ^
    "->K) /\\ ring_homomorphism (" ^ mlrep_tt true ^ ",k) (pF:" ^ mlrep_e ^
    "->K)") in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (CONJUNCTS_THEN2
   (LABEL_TAC "ring") (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "rpt") (CONJUNCTS_THEN2 (LABEL_TAC "ptc")
       (LABEL_TAC "ptt")))
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "rpf") (CONJUNCTS_THEN2 (LABEL_TAC "pfc")
         (LABEL_TAC "pft")))
       (CONJUNCTS_THEN2 (LABEL_TAC "adic") (CONJUNCTS_THEN2
         (LABEL_TAC "res") (CONJUNCTS_THEN2 (LABEL_TAC "rtr")
           (CONJUNCTS_THEN2 (LABEL_TAC "unr") (CONJUNCTS_THEN2 (K ALL_TAC)
             (CONJUNCTS_THEN2 (LABEL_TAC "unp") (CONJUNCTS_THEN2
               (LABEL_TAC "rel1") (LABEL_TAC "rel2")))))))))))) THEN
  REMOVE_THEN "set" (fun th ->
    let cs = CONJUNCTS(MATCH_MP MLRPD_SETTING_FACTS th) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 cs)) THEN
    LABEL_TAC "vdiv" (el 4 cs) THEN LABEL_TAC "hsub" (el 5 cs) THEN
    LABEL_TAC "th1" (el 6 cs) THEN LABEL_TAC "lev" (el 7 cs) THEN
    LABEL_TAC "qn" (el 8 cs) THEN LABEL_TAC "gsub" (el 9 cs)) THEN
  REMOVE_THEN "ring" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "g1" (hd cs) THEN
    LABEL_TAC "dm" (el (length cs - 2) cs) THEN
    LABEL_TAC "dt" (last cs)) THEN
  SUBGOAL_THEN car_tm (LABEL_TAC "car") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN USE_THEN "g1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MLREP_IN_GENS];
    ALL_TAC] THEN
  SUBGOAL_THEN gtr_tm (LABEL_TAC "gtr") THENL
   [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "g1" MATCH_MP_TAC THEN
      USE_THEN "gsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC I [IN_UNION] THEN DISJ1_TAC THEN
      GEN_REWRITE_TAC I [IN_IMAGE] THEN EXISTS_TAC `t:num+int` THEN
      CONJ_TAC THENL [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN dtr_tm (LABEL_TAC "dtr") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "gtr" (MP_TAC o SPEC `(INR d):num+int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MLRPD_IN_GS]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN hom_tm
   (CONJUNCTS_THEN2 (LABEL_TAC "hpt") (LABEL_TAC "hpf")) THENL
   [CONJ_TAC THENL
     [USE_THEN "rpt" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
      USE_THEN "rpf" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism]];
    ALL_TAC];;

let MLRPD_CORE_RING_TAC =
  let peq_tm = mlrpd_abs_tm (fun () ->
    "!x. x IN ring_carrier " ^ mlrep_tr true ^ " ==> (pT:" ^ mlrep_e ^
    "->K) x = (pF:" ^ mlrep_e ^ "->K) x")
  and kin_tm = list_mk_icomb "SUBSET" [mlrpd_kerT_tm; mlrpd_kerF_tm]
  and adt_tm = mlrpd_abs_tm (fun () ->
    "galois_rep_adic " ^ mlrep_q0 ^ " I " ^ mlrep_tt true ^
    " (ring_kernel (" ^ mlrep_tt true ^ ",(k:K ring)) (pF:" ^ mlrep_e ^
    "->K)) (rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and one_tm = mlrep_parse
   (mlrep_cl "1" ^ " IN " ^ mlrep_un ^ " /\\ " ^ mlrep_cl "1" ^ " IN " ^
    mlrep_hq true)
  and dsq_tm = mlrpd_abs_tm (fun () ->
    "!d x. d IN " ^ mlrep_un ^ " /\\ x IN " ^ mlrep_un ^ " /\\ " ^
    mlrep_m3 "d" "d" "x" ^ " IN " ^ mlrep_hq true ^ " ==> ring_mul " ^
    mlrep_tt true ^ " (ring_mul " ^ mlrep_tt true ^ " " ^
    mlrep_hop true "INR d" ^ " " ^ mlrep_hop true "INR d" ^ ") " ^
    mlrep_hop true "INR x" ^ " = ring_1 " ^ mlrep_tt true)
  and dd_tm = mlrep_parse (mlrep_m2 "(d:int)" "d") in
  SUBGOAL_THEN peq_tm (LABEL_TAC "peq") THENL
   [MATCH_MP_TAC MLRPD_HOMOMORPHISMS_EQ_SUBRING THEN
    EXISTS_TAC `k:K ring` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "hpt" ACCEPT_TAC; USE_THEN "hpf" ACCEPT_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [IN_UNION] THEN
    REWRITE_TAC[TAUT
     `a /\ (b \/ c) ==> d <=> (b ==> a ==> d) /\ (c ==> a ==> d)`;
     FORALL_AND_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:num+int` THEN REPEAT DISCH_TAC THEN
      USE_THEN "ptt" (MP_TAC o SPEC `t:num+int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "pft" MATCH_MP_TAC THEN
      USE_THEN "gsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:R` THEN REPEAT DISCH_TAC THEN
      USE_THEN "ptc" (MP_TAC o SPEC `c:R`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "pfc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN kin_tm (LABEL_TAC "kin") THENL
   [REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_gen_tm]
        RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "peq" (fun peq -> FIRST_ASSUM(MP_TAC o MATCH_MP peq)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN adt_tm (LABEL_TAC "adt") THENL
   [MATCH_MP_TAC MLRPD_GALOIS_REP_ADIC_SUBRING THEN
    MAP_EVERY EXISTS_TAC [mlrpd_gen_tm; mlrpd_kerT_tm] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "adic" ACCEPT_TAC;
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN USE_THEN "hpt" ACCEPT_TAC;
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN USE_THEN "hpf" ACCEPT_TAC;
      USE_THEN "kin" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN one_tm STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLRPD_UNIT_CLASS THEN REWRITE_TAC[COPRIME_1];
      USE_THEN "hsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN dsq_tm (LABEL_TAC "dsq") THENL
   [MAP_EVERY X_GEN_TAC [`d:int`; `x:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN (list_mk_icomb "IN" [dd_tm; mlrep_parse mlrep_un])
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [mlrpd_ug_tm; `d:int`; `d:int`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    USE_THEN "dm" (MP_TAC o SPECL [`d:int`; `d:int`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "dm" (MP_TAC o SPECL [dd_tm; `x:int`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "dt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The twist character be (bhom, bdia, btri, bkey) and the character         *)
(* e = \ga. be (chi ga) of the Galois group (ehom, efin). For an element s   *)
(* that raises the roots of unity of order L to the power w and a class d    *)
(* with d d w in H: e s = <d w>, <d> e s = 1 (key); e s = 1 when the class   *)
(* of w lies in H (trivH); the matrices of rho (mats).                       *)
(* ------------------------------------------------------------------------- *)

let MLRPD_CORE_CHAR_TAC =
  let key_tm = mlrpd_abs_tm (fun () ->
    "!(s:A->A) w d. s IN group_carrier " ^ mlrep_gq ^ " /\\ " ^
    "(!z. z IN ring_carrier qb /\\ ring_pow qb z " ^ mlrep_lv ^
    " = ring_1 qb ==> s z = ring_pow qb z w) /\\ d IN " ^ mlrep_un ^
    " /\\ " ^ mlrep_m3 "d" "d" (mlrep_cl "w") ^ " IN " ^ mlrep_hq true ^
    " ==> " ^ mlrep_cl "w" ^ " IN " ^ mlrep_un ^ " /\\ " ^
    mlrpd_be "s" ^ " = " ^
    mlrep_hop true ("INR " ^ mlrep_m2 "d" (mlrep_cl "w")) ^ " /\\ " ^
    "ring_mul " ^ mlrep_tt true ^ " " ^ mlrep_hop true "INR d" ^ " " ^
    mlrpd_be "s" ^ " = ring_1 " ^ mlrep_tt true ^ " /\\ " ^
    mlrpd_be "s" ^ " IN ring_carrier " ^ mlrep_tt true)
  and triv_tm = mlrpd_abs_tm (fun () ->
    "!(ga:A->A) w. ga IN group_carrier " ^ mlrep_gq ^ " /\\ " ^
    "(!z. z IN ring_carrier qb /\\ ring_pow qb z " ^ mlrep_lv ^
    " = ring_1 qb ==> ga z = ring_pow qb z w) /\\ " ^ mlrep_cl "w" ^
    " IN " ^ mlrep_un ^ " /\\ " ^ mlrep_cl "w" ^ " IN " ^ mlrep_hq true ^
    " ==> " ^ mlrpd_be "ga" ^ " = ring_1 " ^ mlrep_tt true)
  and wcl_tm = mlrep_parse (mlrep_cl "(w:num)")
  and wun_tm = mlrep_parse (mlrep_cl "(w:num)" ^ " IN " ^ mlrep_un)
  and chieq s = mlrep_parse
    (mlrpd_chi ("(" ^ s ^ ":A->A)") ^ " = " ^ mlrep_cl "(w:num)") in
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_dia_tm; `p:num`; mlrpd_lv_tm; mlrpd_vq_tm]
    MLRPD_TWIST_CHARACTER) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlrpd_be_v (CONJUNCTS_THEN2 (LABEL_TAC "bhom")
   (CONJUNCTS_THEN2 (LABEL_TAC "bdia") (CONJUNCTS_THEN2 (LABEL_TAC "btri")
     (LABEL_TAC "bkey"))))) THEN
  MP_TAC(ISPECL [`qb:A ring`; mlrpd_lv_tm; mlrpd_tt_v; mlrpd_be_v]
    MLRPD_CYCLOTOMIC_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ehom") (LABEL_TAC "efin")) THEN
  SUBGOAL_THEN key_tm (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`s:A->A`; `w:num`; `d:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN wun_tm ASSUME_TAC THENL
     [MATCH_MP_TAC MLRPD_UNIT_CLASS_OF_ROOT THEN
      MAP_EVERY EXISTS_TAC [mlrpd_h_tm; `d:int`] THEN
      REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (chieq "s") SUBST1_TAC THENL
     [MATCH_MP_TAC MLRPD_CYCLOTOMIC_CHARACTER_EQ THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "bkey" (MP_TAC o SPECL [wcl_tm; `d:int`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && is_comb(lhand(concl th)) &&
         rator(lhand(concl th)) = mlrpd_be_v
      then SUBST1_TAC th else NO_TAC) THEN
    USE_THEN "car" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [mlrpd_ug_tm; `d:int`; wcl_tm] GROUP_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[UNIT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN triv_tm (LABEL_TAC "trivH") THENL
   [MAP_EVERY X_GEN_TAC [`ga:A->A`; `w:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN (chieq "ga") SUBST1_TAC THENL
     [MATCH_MP_TAC MLRPD_CYCLOTOMIC_CHARACTER_EQ THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "btri" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* The matrices of rho over the trace ring and over the Hecke ring. *)
let MLRPD_CORE_MATS_TAC =
  let ghr_tm = mlrpd_abs_tm (fun () ->
    "group_homomorphism (" ^ mlrep_gq ^ ",general_linear_group " ^
    mlrep_tr true ^ ") (rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and mats_tm = mlrpd_abs_tm (fun () ->
    "!ga. ga IN group_carrier " ^ mlrep_gq ^ " ==> ring_matrix " ^
    mlrep_tr true ^ " ((rho:(A->A)->" ^ mlrep_e ^ "^2^2) ga) /\\ " ^
    "ring_matrix " ^ mlrep_tt true ^ " (rho ga)") in
  SUBGOAL_THEN ghr_tm ASSUME_TAC THENL
   [USE_THEN "adic" MP_TAC THEN SIMP_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN mats_tm (LABEL_TAC "mats") THENL
   [X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC (rand(rator ghr_tm) |> dest_pair |> fst) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_gen_tm; mlrpd_rho "ga"; mlrpd_rho "ga"]
        MLRPD_MATRIX_SUBRING) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The clauses of the untwisted representation, one tactic each (the goal    *)
(* is the clause for the witness mlrpd_rhu_tm, its applications reduced).    *)
(* ------------------------------------------------------------------------- *)

(* The representation is adic over the Hecke ring. *)
let MLRPD_CORE_ADIC_TAC =
  MP_TAC(ISPECL
   [mlrpd_k0_tm; `qb:A ring`; `I:A->A`; mlrpd_tt_v; mlrpd_kerF_tm;
    mlrpd_rho_v; mlrpd_e_tm] GALOIS_REP_ADIC_TWIST) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* It reduces to rb. *)
let MLRPD_CORE_RESIDUAL_TAC =
  let wcl_tm = mlrep_parse (mlrep_cl "(w:num)") in
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  USE_THEN "mats" (MP_TAC o SPEC `s:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; mlrpd_lv_tm; `s:A->A`]
    MLRPD_CYCLOTOMIC_EXPONENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  USE_THEN "bdia" (MP_TAC o SPEC wcl_tm) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [mlrpd_tt_v; `k:K ring`; mlrpd_pF_v; mlrpd_hp "INR (c:int)";
    mlrpd_rho "s"] MLRPD_MATRIX_MAP_SCALAR_MUL_1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hpf" ACCEPT_TAC;
      USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pft" (MP_TAC o SPEC `(INR c):num+int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MLREP_IN_GENS]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "th1" MATCH_ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "res" (fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC mlrpd_tr_tm THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "peq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* Trace T_l and determinant l <l> at the Frobenius elements. *)
let MLRPD_CORE_FROB_TAC =
  let nd_tm = mlrep_parse ("~(l divides " ^ mlrep_lv ^ ")")
  and lun_tm = mlrep_parse (mlrep_cl "(l:num)" ^ " IN " ^ mlrep_un)
  and lcl_tm = mlrep_parse (mlrep_cl "(l:num)") in
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN nd_tm ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[DIVIDES_RMUL]
     `!l a p:num. ~(l divides a * p) ==> ~(l divides a)`) THEN
    EXISTS_TAC `p:num` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mlrpd_gq "f") ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_FROBENIUS_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `l:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN lun_tm ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_UNIT_CLASS THEN
    MP_TAC(SPECL [`l:num`; mlrpd_lv_tm] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; mlrpd_lv_tm; mlrpd_vq_tm; lcl_tm]
    MLREP_TWIST_CLASS_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "key" (MP_TAC o SPECL [`f:A->A`; `l:num`; `d:int`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; mlrpd_lv_tm;
      `f:A->A`; `z:A`] MLRPD_FROBENIUS_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    STRIP_TAC] THEN
  USE_THEN "rtr" (MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `d:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "mats" (MP_TAC o SPEC `f:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_gen_tm; mlrpd_rho "f"; mlrpd_rho "f"]
    MLRPD_MATRIX_SUBRING) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC MLRPD_TWIST_TRACE_DET THEN
  EXISTS_TAC (mlrpd_hp "INR (d:int)") THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "g1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GENS];
    REWRITE_TAC[RING_OF_NUM];
    USE_THEN "dsq" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC];;

(* Unramified outside L p: an inertia element at l fixes the roots of unity *)
(* of order L, so its character is 1.                                        *)
let MLRPD_CORE_UNRAM_TAC =
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "unr" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP;
              MLRPD_MATRIX_OPS_SUBRING] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN (mlrpd_gq "sg") ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated (qb:A ring) v`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "trivH" (MP_TAC o SPECL [`sg:A->A`; `1:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `z:A`] RING_POW_1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; mlrpd_lv_tm;
      `sg:A->A`; `z:A`] MLRPD_INERTIA_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_LID THEN REWRITE_TAC[RING_MATRIX_1];;

(* ------------------------------------------------------------------------- *)
(* The common part of the clauses at an inertia element sg at a prime q of   *)
(* Tp UNION Q that raises the q-th roots of unity to the power u, u = 1      *)
(* modulo L DIV q (assumptions of the goal): the facts of the level at q, sg *)
(* raises the roots of unity of order L to the power u, a class d with       *)
(* d d u in H, e sg = <d u>, <d> e sg = 1, the matrices of rho sg.           *)
(* ------------------------------------------------------------------------- *)

let MLRPD_CORE_INERTIA_TAC =
  let ldq_tm = mlrep_parse (mlrep_lv ^ " DIV q")
  and qeq_tm = mlrep_parse ("q * (" ^ mlrep_lv ^ " DIV q) = " ^ mlrep_lv)
  and ucl_tm = mlrep_parse (mlrep_cl "(u:num)") in
  USE_THEN "lev" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `q:num`; ldq_tm; `v:A->bool`; `m:A->bool`; `sg:A->A`;
    `u:num`] MLRPD_INERTIA_EXPONENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MLRPD_USE_EQ_TAC qeq_tm (FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgact")) THEN
  SUBGOAL_THEN (mlrpd_gq "sg") ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated (qb:A ring) v`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; mlrpd_lv_tm; mlrpd_vq_tm; ucl_tm]
    MLREP_TWIST_CLASS_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "key" (MP_TAC o SPECL [`sg:A->A`; `u:num`; `d:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "mats" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;
let mlrpd_hd_tm = mlrpd_hp "INR (d:int)"
and mlrpd_hdu_tm = mlrpd_hp ("INR " ^ mlrep_m2 "(d:int)" (mlrep_cl "(u:num)"))
and mlrpd_hu_tm = mlrpd_hp ("INR " ^ mlrep_cl "(u:num)");;
let mlrpd_eq2_tm = mlrpd_abs_tm (fun () ->
  "ring_mul " ^ mlrep_tt true ^ " " ^ mlrpd_be "(sg:A->A)" ^ " " ^
  mlrep_hop true ("INR " ^ mlrep_m2 "(d:int)" (mlrep_cl "(u:num)")) ^
  " = " ^ mlrep_hop true ("INR " ^ mlrep_cl "(u:num)"));;

(* e sg * <d u> = <u> (assumptions of MLRPD_CORE_INERTIA_TAC). *)
let MLRPD_CORE_EQ2_TAC =
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_hd_tm; mlrpd_hu_tm; mlrpd_bechi "sg"]
    MLRPD_ROOT_SQUARE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dsq" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = mlrpd_bechi "sg"
    then GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [SYM th]
    else NO_TAC) THEN
  DISCH_THEN ACCEPT_TAC;;

(* The relation at an inertia element at a prime of Tp UNION Q. *)
let MLRPD_CORE_R2_TAC =
  let eq1_tm = mlrpd_abs_tm (fun () ->
    "ring_mul " ^ mlrep_tt true ^ " " ^ mlrpd_be "(sg:A->A)" ^ " " ^
    mlrep_hop true "INR (d:int)" ^ " = ring_1 " ^ mlrep_tt true)
  and intr_tm = mlrpd_abs_tm (fun () ->
    mlrep_hop true "INR (d:int)" ^ " IN ring_carrier " ^ mlrep_tr true ^
    " /\\ " ^
    mlrep_hop true ("INR " ^ mlrep_m2 "(d:int)" (mlrep_cl "(u:num)")) ^
    " IN ring_carrier " ^ mlrep_tr true) in
  MAP_EVERY X_GEN_TAC
   [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`] THEN
  STRIP_TAC THEN MLRPD_CORE_INERTIA_TAC THEN
  USE_THEN "rel1" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN intr_tm STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "dtr" MATCH_MP_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [mlrpd_ug_tm; `d:int`; mlrep_parse (mlrep_cl "(u:num)")]
        GROUP_MUL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[UNIT_GROUP]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mlrpd_tt_v; mlrpd_gen_tm; mlrpd_bechi "sg"; mlrpd_bechi "sg";
    mlrpd_hd_tm; mlrpd_hdu_tm; mlrpd_rho "sg"; mlrpd_rho "sg"]
   MLRPD_UNTWIST_RELATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MLRPD_USE_EQ_TAC eq1_tm
   (MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_hd_tm; mlrpd_bechi "sg"]
      RING_MUL_SYM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]) THEN
  MLRPD_USE_EQ_TAC mlrpd_eq2_tm MLRPD_CORE_EQ2_TAC THEN
  TRY(DISCH_THEN ACCEPT_TAC);;

(* The relation between a Frobenius element and an inertia element at a     *)
(* prime of Q.                                                              *)
let MLRPD_CORE_R2P_TAC =
  let ldq_tm = mlrep_parse (mlrep_lv ^ " DIV q")
  and qeq_tm = mlrep_parse ("q * (" ^ mlrep_lv ^ " DIV q) = " ^ mlrep_lv)
  and wcl_tm = mlrep_parse (mlrep_cl "(w:num)")
  and he_tm = mlrpd_hp "INR (e:int)" and hq_tm = mlrpd_hp "INL (q:num)"
  and a2_tm = mlrpd_abs_tm (fun () ->
    "ring_mul " ^ mlrep_tr true ^ " " ^ mlrep_hop true "INR (e:int)" ^ " " ^
    mlrep_hop true "INL (q:num)")
  and eq3_tm = mlrpd_abs_tm (fun () ->
    "ring_mul " ^ mlrep_tt true ^ " " ^ mlrpd_be "(fq:A->A)" ^ " (ring_mul " ^
    mlrep_tr true ^ " " ^ mlrep_hop true "INR (e:int)" ^ " " ^
    mlrep_hop true "INL (q:num)" ^ ") = " ^ mlrep_hop true "INL (q:num)") in
  let intr_tm = mk_conj
   (list_mk_icomb "IN" [a2_tm; list_mk_icomb "ring_carrier" [mlrpd_tr_tm]],
    list_mk_icomb "IN" [mlrpd_hdu_tm;
                        list_mk_icomb "ring_carrier" [mlrpd_tr_tm]])
  and hqin_tm = mk_conj
   (list_mk_icomb "IN" [hq_tm; list_mk_icomb "ring_carrier" [mlrpd_tr_tm]],
    list_mk_icomb "IN" [hq_tm; list_mk_icomb "ring_carrier" [mlrpd_tt_v]]) in
  MAP_EVERY X_GEN_TAC
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) IN Tp UNION Q` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MLRPD_CORE_INERTIA_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `q:num`; ldq_tm; `v:A->bool`; `m:A->bool`; `fq:A->A`]
   MLRPD_FROBENIUS_EXPONENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MLRPD_USE_EQ_TAC qeq_tm (FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fqact")))) THEN
  SUBGOAL_THEN (mlrpd_gq "fq") ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_FROBENIUS_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; mlrpd_lv_tm; mlrpd_vq_tm; wcl_tm]
    MLREP_TWIST_CLASS_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "key" (MP_TAC o SPECL [`fq:A->A`; `w:num`; `e:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "mats" (MP_TAC o SPEC `fq:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "rel2" (MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
    `d:int`; `w:num`; `e:int`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN USE_THEN "fqact" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLRPD_ROOT_POW_DIVIDES THEN EXISTS_TAC `q:num` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "vdiv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN hqin_tm STRIP_ASSUME_TAC THENL
   [USE_THEN "gtr" (MP_TAC o SPEC `(INL q):num+int`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MLRPD_IN_GS] THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN intr_tm STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [USE_THEN "dtr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "dtr" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [mlrpd_ug_tm; `d:int`; mlrep_parse (mlrep_cl "(u:num)")]
        GROUP_MUL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[UNIT_GROUP]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mlrpd_tt_v; mlrpd_gen_tm; mlrpd_bechi "fq"; mlrpd_bechi "sg"; a2_tm;
    mlrpd_hdu_tm; mlrpd_rho "fq"; mlrpd_rho "sg"]
   MLRPD_UNTWIST_RELATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MLRPD_USE_EQ_TAC eq3_tm
   (REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a c t.
        a IN ring_carrier r /\ c IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r a c = ring_1 r
        ==> ring_mul r c (ring_mul r a t) = t`) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  MLRPD_USE_EQ_TAC mlrpd_eq2_tm MLRPD_CORE_EQ2_TAC THEN
  TRY(DISCH_THEN ACCEPT_TAC);;

(* Unipotent on inertia at the primes q dividing N exactly once, other than *)
(* p, outside Tp: q is not in Tp UNION Q, an inertia element at q is 1      *)
(* modulo every prime of Tp UNION Q on the roots of unity, its class lies   *)
(* in H and its character is 1.                                             *)
let MLRPD_CORE_UNIP_TAC =
  let one_tr = mlrpd_abs_tm (fun () ->
    "(ring_matrix_1 " ^ mlrep_tr true ^ "):" ^ mlrep_e ^ "^2^2") in
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  USE_THEN "unp" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  DISCH_THEN(LABEL_TAC "unq") THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((q:num) IN Tp UNION Q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION] THEN DISCH_TAC THEN
    USE_THEN "qn" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mlrpd_gq "sg") ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPD_INERTIA_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated (qb:A ring) v`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mats" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; mlrpd_lv_tm; `sg:A->A`]
    MLRPD_CYCLOTOMIC_EXPONENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sgact"))))) THEN
  USE_THEN "trivH" (MP_TAC o SPECL [`sg:A->A`; `w:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC MLRPD_TW_UNITS_EXPONENT_ONE THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; mlrpd_lv_tm; `q:num`; `v:A->bool`; `m:A->bool`;
      `sg:A->A`; `w:num`; `t:num`] MLRPD_INERTIA_EXPONENT_AWAY) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "vdiv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`q:num`; `t:num`] DIVIDES_PRIME_PRIME) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((q:num) IN Tp UNION Q)` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_rho "sg"] RING_MATRIX_MUL_LID) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "unq" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_gen_tm; mlrpd_rho "sg"]
    MLRPD_MATRIX_CHARPOLY_SUBRING) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [mlrpd_tt_v; mlrpd_gen_tm; one_tr]
    MLRPD_MATRIX_CHARPOLY_SUBRING) THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_MATRIX_1]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MLRPD_MATRIX_OPS_SUBRING] THEN DISCH_THEN ACCEPT_TAC;;

(* The tie: rho s = <e> rhu s when s raises the roots of unity of order L   *)
(* to the power w and e e w lies in H.                                      *)
let MLRPD_CORE_TIE_TAC =
  let he_tm = mlrpd_hp "INR (e:int)" in
  let eq_tm = mlrpd_abs_tm (fun () ->
    "ring_mul " ^ mlrep_tt true ^ " " ^ mlrep_hop true "INR (e:int)" ^ " " ^
    mlrpd_be "(s:A->A)" ^ " = ring_1 " ^ mlrep_tt true) in
  MAP_EVERY X_GEN_TAC [`s:A->A`; `w:num`; `e:int`] THEN STRIP_TAC THEN
  USE_THEN "key" (MP_TAC o SPECL [`s:A->A`; `w:num`; `e:int`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "mats" (MP_TAC o SPEC `s:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   (list_mk_icomb "IN" [he_tm; list_mk_icomb "ring_carrier" [mlrpd_tt_v]])
  ASSUME_TAC THENL
   [USE_THEN "car" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [mlrpd_tt_v; mlrpd_sc (fun () -> mlrep_hop true "INR (e:int)");
    mlrpd_sc (fun () -> mlrpd_be "(s:A->A)"); mlrpd_rho "s"]
   RING_MATRIX_MUL_ASSOC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_SCALAR THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_MATRIX_SCALAR THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [mlrpd_tt_v; he_tm; mlrpd_bechi "s"]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_MUL)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MLRPD_USE_EQ_TAC eq_tm (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_MUL_LID THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* MLRPD_UNTWIST_CORE: the untwisting with the Hecke ring and the            *)
(* operators as variables; the conclusion of MLREP_RING is a hypothesis.     *)
(* ------------------------------------------------------------------------- *)

let MLRPD_UNTWIST_CORE = prove
 (mlrpd_abs_tm mlrpd_core_text,
  MLRPD_CORE_START_TAC THEN MLRPD_CORE_RING_TAC THEN MLRPD_CORE_CHAR_TAC THEN
  MLRPD_CORE_MATS_TAC THEN
  EXISTS_TAC mlrpd_rhu_tm THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   [MLRPD_CORE_ADIC_TAC; MLRPD_CORE_RESIDUAL_TAC; MLRPD_CORE_FROB_TAC;
    MLRPD_CORE_UNRAM_TAC; MLRPD_CORE_R2_TAC; MLRPD_CORE_R2P_TAC;
    MLRPD_CORE_UNIP_TAC; MLRPD_CORE_TIE_TAC]);;

(* ========================================================================= *)
(* THE UNTWISTING OVER THE PORT'S HECKE RING.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* MLREP_UNTWIST_ANY: for EVERY representation rho over the trace ring with  *)
(* the clauses of the twisted representation there is the untwisted          *)
(* representation rhu over the Hecke ring: adic, reducing to rb, trace T_l   *)
(* and determinant l <l> at the Frobenius elements, unramified outside L p,  *)
(* the relations at the primes of Tp UNION Q and of Q, unipotent on          *)
(* inertia, and rho s = <e> rhu s. By instantiation of the variables of      *)
(* MLRPD_UNTWIST_CORE and MLREP_RING.                                        *)
(* ------------------------------------------------------------------------- *)

let MLREP_UNTWIST_ANY =
  let stm = mlrep_parse (mlrpd_untwist_text ()) in
  let vars,body = strip_forall stm in
  let a1,r1 = dest_imp body in
  let pvs,r2 = strip_forall r1 in
  let a2,r3 = dest_imp r2 in
  let rv,r4 = dest_forall r3 in
  let a3 = lhand r4 in
  let th_set = ASSUME a1 in
  let th_ring = MP (SPECL vars MLREP_RING) th_set in
  let c2 = CONJUNCTS (ASSUME a2) in
  let th_pt = end_itlist CONJ (fst(chop_list 3 c2))
  and th_pf = end_itlist CONJ (snd(chop_list 3 c2)) in
  let core = MLRPD_CONC (SPECL
   (vars @ [mlrpd_tt_v; mlrpd_hop_v; mlrpd_hco_v] @ pvs @ [rv])
   MLRPD_UNTWIST_CORE) in
  let th = MP core
   (CONJ th_set (CONJ th_ring (CONJ th_pt (CONJ th_pf (ASSUME a3))))) in
  GENL vars (DISCH a1 (GENL pvs (DISCH a2 (GEN rv (DISCH a3 th)))));;

the_interface := ml_aut_repchi_untwist_saved_interface;;
type_invention_error := ml_aut_repchi_untwist_saved_tie;;
