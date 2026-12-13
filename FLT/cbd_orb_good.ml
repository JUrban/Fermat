(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison: the good primes.  *)
(* At a prime where everything is integral and the discriminant is a unit,   *)
(* an x whose (twisted) conjugate of the element is integral is a product    *)
(* of an element of the (twisted) centralizer and an integral element;       *)
(* hence the indicator of the integral points is a (twisted) section         *)
(* function there.                                                           *)
(*                                                                           *)
(* STATEMENTS:                                                               *)
(*   GL2_INTEGRAL_CONJUGATE_CENTRALIZER           r a DVR, kf its fractions  *)
(*   GL2_INTEGRAL_TWISTED_CONJUGATE_CENTRALIZER   the setting                *)
(*                              unramified_cyclic_dvr_extension of li0       *)
(*   ORB_GOOD_LOCAL             at the completion of k at v                  *)
(*   ORB_GOOD_TWISTED_LOCAL     at the fibre ring of l above v               *)
(*   ORB_RATIONAL_GOOD_PRIMES   a rational c (elliptic), d, y: finitely many *)
(*                              primes are not good                          *)
(*   ORB_GOOD_SECTION           the section functions                        *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS (no number fields):                                *)
(*   the plain lemma for a monomorphism r -> kf and an element all of whose  *)
(*   conjugates over r have a cyclic vector (GL2_INTEGRAL_CONJUGATE_         *)
(*   CENTRALIZER_CYCLIC; local rings: GL2_REGULAR_SEMISIMPLE_CYCLIC_VECTOR_  *)
(*   LOCAL); twisted conjugacy of elements with the same twisted norm by a   *)
(*   Poincare series, over a ring with a residue field on which the iterates *)
(*   of the endomorphism are different (GL2_TWISTED_CONJUGATE_SAME_NORM:     *)
(*   no completeness, any residue characteristic) and over a product of      *)
(*   rings permuted in one cycle (GL2_PRODUCT_RING_TWISTED_CONJUGATE_SAME_   *)
(*   NORM); from conjugacy to twisted conjugacy in a group (GROUP_TWISTED_   *)
(*   CENTRALIZER_DECOMPOSITION); general linear groups of product rings by   *)
(*   components; multiplication by central elements.                         *)
(*                                                                           *)
(* PART 2, THE GOOD PRIMES. One prime above v:                               *)
(* INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION gives the setting of the      *)
(* twisted lemma.                                                            *)
(* Several primes: the plain lemma at every prime above v, glued, and the    *)
(* Poincare series with the idempotent of one prime (PRIME_FIBRE_GALOIS_     *)
(* CYCLE, SEMILOCAL_INTEGRAL_SET_PRODUCT, PRIME_FIBRE_SPLIT_COMPLETELY of    *)
(* FLT/splitfibre.ml). Integral units of K_v stay integral units above v by  *)
(* the valuations. Rational matrices are integral at almost all primes       *)
(* because their entries are adeles; the discriminant of an elliptic element *)
(* is not zero. In ORB_GOOD_SECTION the scalar z is central, so the          *)
(* (twisted) centralizer and the integrality condition are those of the      *)
(* rational element, and the integral over the centralizer is the measure of *)
(* a translate of its integral points (HAAR_SECTION_MEASURE_TRANSLATE).      *)
(*                                                                           *)
(* The file uses theorems of FLT/cbd_inert_place.ml and FLT/splitfibre.ml.   *)
(* Three general lemmas are those of FLT/cbd_orb_normclass.ml:               *)
(* RING_MATRIX_MAP_ITER, RING_MATRIX_MAP_ITER_FIXED,                         *)
(* GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP.                                   *)
(*                                                                           *)
(* Loading: the needs lines below. The file pins the numeral priorities      *)
(* after its needs lines and restores the interface at its end;              *)
(* type_invention_error is on for its own text.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 67 theorems of this file are kept.  *)

let cbd_orb_good_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
(* INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION.                              *)
type_invention_error := false;;
needs "FLT/cbd_inert_place.ml";;
(* PRIME_FIBRE_SPLIT_COMPLETELY, PRIME_FIBRE_GALOIS_CYCLE,                   *)
(* SEMILOCAL_INTEGRAL_SET_PRODUCT (s1).                                      *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* RING_MATRIX_MAP_ITER, RING_MATRIX_MAP_ITER_FIXED,                         *)
(* GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP (o1).                              *)
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
type_invention_error := true;;

let cbd_orb_good_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of a conjugate x^-1 c x in the general linear       *)
(* group; regular semisimple elements under ring homomorphisms.              *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_CONJUGATE_TRACE_DET = prove
 (`!(r:A ring) (x:A^N^N) c.
        x IN group_carrier(general_linear_group r) /\
        c IN group_carrier(general_linear_group r)
        ==> ring_matrix_trace r
              (group_mul (general_linear_group r)
                 (group_inv (general_linear_group r) x)
                 (group_mul (general_linear_group r) c x)) =
            ring_matrix_trace r c /\
            ring_matrix_det r
              (group_mul (general_linear_group r)
                 (group_inv (general_linear_group r) x)
                 (group_mul (general_linear_group r) c x)) =
            ring_matrix_det r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group r)
      (group_inv (general_linear_group r) x)
      (group_mul (general_linear_group r) c x) =
    group_mul (general_linear_group r)
      (group_inv (general_linear_group r) x)
      (group_mul (general_linear_group r) c
         (group_inv (general_linear_group r)
            (group_inv (general_linear_group r) (x:A^N^N))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^N^N)group`; `x:A^N^N`]
    GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_inv (general_linear_group r) (x:A^N^N)`,`z:A^N^N`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_CONJUGATE; RING_MATRIX_TRACE_CONJUGATE]);;

let GL2_DISCRIMINANT_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (m:A^2^2).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_sub r'
              (ring_pow r' (ring_matrix_trace r' (ring_matrix_map f m)) 2)
              (ring_mul r' (ring_of_num r' 4)
                 (ring_matrix_det r' (ring_matrix_map f m))) =
            f(ring_sub r (ring_pow r (ring_matrix_trace r m) 2)
                (ring_mul r (ring_of_num r 4) (ring_matrix_det r m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace r' (ring_matrix_map (f:A->B) (m:A^2^2)) =
    f(ring_matrix_trace r m) /\
    ring_matrix_det r' (ring_matrix_map f m) = f(ring_matrix_det r m)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
      MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
               RING_MATRIX_TRACE_IN_CARRIER]);;

(* If h is a monomorphism and the scalar matrix of the discriminant of h(c0) *)
(* is the image of an element of GL2(r), the discriminant of c0 is a unit.   *)

let GL2_REGULAR_SEMISIMPLE_MONOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (c0:A^2^2).
        ring_monomorphism(r,r') h /\ ring_matrix r c0 /\
        ring_matrix_scalar r'
          (ring_sub r'
             (ring_pow r' (ring_matrix_trace r' (ring_matrix_map h c0)) 2)
             (ring_mul r' (ring_of_num r' 4)
                (ring_matrix_det r' (ring_matrix_map h c0)))) IN
        IMAGE (ring_matrix_map h)
              (group_carrier(general_linear_group r):A^2^2->bool)
        ==> gl2_regular_semisimple r c0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `c0:A^2^2`]
    GL2_DISCRIMINANT_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `dl = ring_sub r (ring_pow r (ring_matrix_trace r (c0:A^2^2)) 2)
           (ring_mul r (ring_of_num r 4) (ring_matrix_det r c0))` THEN
  SUBGOAL_THEN `(dl:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN
    SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix r (g0:A^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_scalar r (dl:A):A^2^2 = g0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `r':B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
                 (ASSUME `ring_homomorphism(r,r') (h:A->B)`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(g0:A^2^2) IN group_carrier(general_linear_group r)` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise maps of matrices that commute. (The iterates of an entrywise    *)
(* map: RING_MATRIX_MAP_ITER, RING_MATRIX_MAP_ITER_FIXED of                  *)
(* FLT/cbd_orb_normclass.ml.)                                                *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_COMMUTE = prove
 (`!(r:A ring) (f:A->A) (u:A->B) (f':B->B) (m:A^N^M).
        ring_matrix r m /\ (!x. x IN ring_carrier r ==> u(f x) = f'(u x))
        ==> ring_matrix_map u (ring_matrix_map f m) =
            ring_matrix_map f' (ring_matrix_map u m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_eq o snd o dest_imp o snd o
    dest_forall o concl)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The plain lemma. Let h be a monomorphism of rings from r to kf and c0 an  *)
(* element of GL2(r) such that every element of GL2(r) with the trace and    *)
(* the determinant of c0 has a cyclic vector (a vector that forms a basis    *)
(* of r^2 with its image). If x in GL2(kf) conjugates h(c0) into the image   *)
(* of GL2(r), then x is a product of an element of the centralizer of h(c0)  *)
(* and an element of the image of GL2(r). (The conjugate has the trace and   *)
(* the determinant of c0, hence is conjugate to c0 inside GL2(r) by          *)
(* GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET.) The hypothesis holds when r *)
(* is a local ring and the discriminant of c0 is a unit                      *)
(* (LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES), and for products of local    *)
(* rings (PART 2).                                                           *)
(* ------------------------------------------------------------------------- *)

let GL2_INTEGRAL_CONJUGATE_CENTRALIZER_CYCLIC = prove
 (`!(r:B ring) (kf:A ring) (h:B->A) (c0:B^2^2) (x:A^2^2).
     ring_monomorphism(r,kf) h /\
     c0 IN group_carrier(general_linear_group r) /\
     (!m:B^2^2. m IN group_carrier(general_linear_group r) /\
          ring_matrix_trace r m = ring_matrix_trace r c0 /\
          ring_matrix_det r m = ring_matrix_det r c0
          ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                    ring_unit r (ring_matrix_det r
                      (ring_mat2 p (ring_add r (ring_mul r (m$1$1) p)
                                               (ring_mul r (m$1$2) q))
                                 q (ring_add r (ring_mul r (m$2$1) p)
                                               (ring_mul r (m$2$2) q))))) /\
     x IN group_carrier(general_linear_group kf) /\
     group_mul (general_linear_group kf)
       (group_inv (general_linear_group kf) x)
       (group_mul (general_linear_group kf) (ring_matrix_map h c0) x) IN
     IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
     ==> ?t y. t IN group_centralizer (general_linear_group kf)
                      {ring_matrix_map h c0} /\
               y IN IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r)) /\
               x = group_mul (general_linear_group kf) t y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))
  THEN
  GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:B^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:B ring`; `kf:A ring`; `h:B->A`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(ring_matrix_map (h:B->A) (c0:B^2^2)) IN
    group_carrier(general_linear_group kf) /\
    (ring_matrix_map (h:B->A) (m0:B^2^2)) IN
    group_carrier(general_linear_group kf)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (m0:B^2^2) /\ ring_matrix r (c0:B^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  (* m0 has the trace and the determinant of c0 *)
  SUBGOAL_THEN
   `ring_matrix_trace kf (ring_matrix_map (h:B->A) (m0:B^2^2)) =
    h(ring_matrix_trace r m0) /\
    ring_matrix_trace kf (ring_matrix_map h (c0:B^2^2)) =
    h(ring_matrix_trace r c0) /\
    ring_matrix_det kf (ring_matrix_map h m0) = h(ring_matrix_det r m0) /\
    ring_matrix_det kf (ring_matrix_map h c0) = h(ring_matrix_det r c0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_TRACE_MAP; MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
      MATCH_MP_TAC RING_MATRIX_DET_MAP; MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace r (m0:B^2^2) = ring_matrix_trace r (c0:B^2^2) /\
    ring_matrix_det r m0 = ring_matrix_det r c0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:A ring`; `x:A^2^2`;
                   `ring_matrix_map (h:B->A) (c0:B^2^2)`]
      GENERAL_LINEAR_GROUP_CONJUGATE_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism])
    THEN MESON_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  (* hence m0 is conjugate to c0 inside GL2(r) *)
  MP_TAC(ISPECL [`r:B ring`; `c0:B^2^2`]
    GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cyc" ACCEPT_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE LAND_CONV [IN_IMAGE] o
             SPEC `m0:B^2^2`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(ring_matrix_map (h:B->A) (y0:B^2^2)) IN
    group_carrier(general_linear_group kf)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the equation over kf: h(m0) = (y^-1 c) y with y = h(y0) *)
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (m0:B^2^2) =
    group_mul (general_linear_group kf)
      (group_mul (general_linear_group kf)
         (group_inv (general_linear_group kf)
            (ring_matrix_map h (y0:B^2^2)))
         (ring_matrix_map h (c0:B^2^2)))
      (ring_matrix_map h y0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (general_linear_group kf) x
       (group_inv (general_linear_group kf)
          (ring_matrix_map (h:B->A) (y0:B^2^2)))`;
    `ring_matrix_map (h:B->A) (y0:B^2^2)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    X_GEN_TAC `w:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
    TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group kf)
        (group_mul (general_linear_group kf) x
           (group_mul (general_linear_group kf)
              (group_mul (general_linear_group kf)
                 (group_inv (general_linear_group kf)
                    (ring_matrix_map (h:B->A) (y0:B^2^2)))
                 (ring_matrix_map h (c0:B^2^2)))
              (ring_matrix_map h y0)))
        (group_inv (general_linear_group kf) (ring_matrix_map h y0))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group kf)
        (group_mul (general_linear_group kf)
           (group_inv (general_linear_group kf)
              (ring_matrix_map (h:B->A) (y0:B^2^2)))
           (ring_matrix_map h (c0:B^2^2)))
        (ring_matrix_map h y0) =
      group_mul (general_linear_group kf)
        (group_inv (general_linear_group kf) x)
        (group_mul (general_linear_group kf) (ring_matrix_map h c0) x)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; GROUP_TAC];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y0:B^2^2` THEN
    ASM_REWRITE_TAC[];
    GROUP_TAC]);;

(* In a local ring every 2 x 2 matrix with unit discriminant has a cyclic    *)
(* vector among (1,0), (0,1), (1,1).                                         *)

let GL2_REGULAR_SEMISIMPLE_CYCLIC_VECTOR_LOCAL = prove
 (`!(r:B ring) (c0:B^2^2).
     local_ring r /\ gl2_regular_semisimple r c0
     ==> !m:B^2^2. m IN group_carrier(general_linear_group r) /\
          ring_matrix_trace r m = ring_matrix_trace r c0 /\
          ring_matrix_det r m = ring_matrix_det r c0
          ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                    ring_unit r (ring_matrix_det r
                      (ring_mat2 p (ring_add r (ring_mul r (m$1$1) p)
                                               (ring_mul r (m$1$2) q))
                                 q (ring_add r (ring_mul r (m$2$1) p)
                                               (ring_mul r (m$2$2) q))))`,
  let cv1 = RING_RULE
   `ring_sub r
      (ring_mul r (ring_1 r)
         (ring_add r (ring_mul r c (ring_1 r)) (ring_mul r e (ring_0 r))))
      (ring_mul r
         (ring_add r (ring_mul r a (ring_1 r)) (ring_mul r b (ring_0 r)))
         (ring_0 r)) = (c:A)`
  and cv2 = RING_RULE
   `ring_sub r
      (ring_mul r (ring_0 r)
         (ring_add r (ring_mul r c (ring_0 r)) (ring_mul r e (ring_1 r))))
      (ring_mul r
         (ring_add r (ring_mul r a (ring_0 r)) (ring_mul r b (ring_1 r)))
         (ring_1 r)) = ring_neg r (b:A)`
  and cv3 = RING_RULE
   `ring_sub r
      (ring_mul r (ring_1 r)
         (ring_add r (ring_mul r c (ring_1 r)) (ring_mul r e (ring_1 r))))
      (ring_mul r
         (ring_add r (ring_mul r a (ring_1 r)) (ring_mul r b (ring_1 r)))
         (ring_1 r)) = ring_sub r (ring_add r c e) (ring_add r a (b:A))` in
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:B`; `e:B`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit r
     (ring_sub r (ring_pow r (ring_matrix_trace r (c0:B^2^2)) 2)
        (ring_mul r (ring_of_num r 4) (ring_matrix_det r c0)))` THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `a:B`; `b:B`; `c:B`; `e:B`]
    LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 r:B`; `ring_0 r:B`];
    MAP_EVERY EXISTS_TAC [`ring_0 r:B`; `ring_1 r:B`];
    MAP_EVERY EXISTS_TAC [`ring_1 r:B`; `ring_1 r:B`]] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL;
               cv1; cv2; cv3]);;

(* ------------------------------------------------------------------------- *)
(* GL2_INTEGRAL_CONJUGATE_CENTRALIZER: any discrete valuation ring r with    *)
(* field of fractions kf through h.                                          *)
(* ------------------------------------------------------------------------- *)

let GL2_INTEGRAL_CONJUGATE_CENTRALIZER = prove
 (`!(r:B ring) (kf:A ring) (h:B->A) (c0:B^2^2) (x:A^2^2).
     DVR r /\ field_of_fractions (r,kf) h /\
     c0 IN group_carrier(general_linear_group r) /\
     gl2_regular_semisimple r c0 /\
     x IN group_carrier(general_linear_group kf) /\
     group_mul (general_linear_group kf)
       (group_inv (general_linear_group kf) x)
       (group_mul (general_linear_group kf) (ring_matrix_map h c0) x) IN
     (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
     ==> ?t y. t IN group_centralizer (general_linear_group kf)
                      {ring_matrix_map h c0} /\
               y IN (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) /\
               x = group_mul (general_linear_group kf) t y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GL2_INTEGRAL_CONJUGATE_CENTRALIZER_CYCLIC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_CYCLIC_VECTOR_LOCAL THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DVR]]);;
(* ------------------------------------------------------------------------- *)
(* Twisted sums sum_(i<n) u_i f^i(x) for a ring endomorphism f: they are     *)
(* additive in x; if the iterates f^i (i < n) of an endomorphism of a field  *)
(* are pairwise different, a twisted sum that vanishes identically has       *)
(* u_0 = 0 (from RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR, the independence   *)
(* of characters), also for combinations of four sums.                       *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_ITER_LINEAR = prove
 (`!(L:C ring) (f:C->C) (n:num) (u:num->C).
        ring_homomorphism(L,L) f /\ (!i. u i IN ring_carrier L)
        ==> ring_sum L {i | i < n}
              (\i. ring_mul L (u i) (ITER i f (ring_0 L))) = ring_0 L /\
            (!x y. x IN ring_carrier L /\ y IN ring_carrier L
                   ==> ring_sum L {i | i < n}
                         (\i. ring_mul L (u i) (ITER i f (ring_add L x y))) =
                       ring_add L
                        (ring_sum L {i | i < n}
                           (\i. ring_mul L (u i) (ITER i f x)))
                        (ring_sum L {i | i < n}
                           (\i. ring_mul L (u i) (ITER i f y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ITER) THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier L ==> ITER i (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `i:num`
     (ASSUME `!n. ring_homomorphism(L,L) (ITER n (f:C->C))`)) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `ITER i (f:C->C) (ring_0 L) = ring_0 L` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. ITER i (f:C->C) (ring_add L x y) =
          ring_add L (ITER i f x) (ITER i f y)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD (SPEC `i:num`
       (ASSUME `!n. ring_homomorphism(L,L) (ITER n (f:C->C))`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_SUM_ADD; RING_MUL;
                 FINITE_NUMSEG_LT]]);;

let RING_HOMOMORPHISM_ITER_INDEPENDENT = prove
 (`!(L:C ring) (f:C->C) (n:num) (u:num->C).
        field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
               ==> i = j) /\
        (!i. u i IN ring_carrier L) /\
        (!x. x IN ring_carrier L
             ==> ring_sum L {i | i < n}
                   (\i. ring_mul L (u i) (ITER i f x)) = ring_0 L)
        ==> u 0 = ring_0 L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `ring_1 (L:C ring)`;
                 `ring_0 (L:C ring)`; `u:num->C`; `u:num->C`]
    RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1; RING_0] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_SUM;
                 RING_0];
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_0]]);;

let RING_HOMOMORPHISM_ITER_INDEPENDENT_4 = prove
 (`!(L:C ring) (f:C->C) (n:num) c1 c2 c3 c4
    (u1:num->C) (u2:num->C) (u3:num->C) (u4:num->C).
        field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
               ==> i = j) /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\
        c3 IN ring_carrier L /\ c4 IN ring_carrier L /\
        (!i. u1 i IN ring_carrier L) /\ (!i. u2 i IN ring_carrier L) /\
        (!i. u3 i IN ring_carrier L) /\ (!i. u4 i IN ring_carrier L) /\
        (!x. x IN ring_carrier L
             ==> ring_add L
                  (ring_add L
                    (ring_mul L c1
                      (ring_sum L {i | i < n}
                        (\i. ring_mul L (u1 i) (ITER i f x))))
                    (ring_mul L c2
                      (ring_sum L {i | i < n}
                        (\i. ring_mul L (u2 i) (ITER i f x)))))
                  (ring_add L
                    (ring_mul L c3
                      (ring_sum L {i | i < n}
                        (\i. ring_mul L (u3 i) (ITER i f x))))
                    (ring_mul L c4
                      (ring_sum L {i | i < n}
                        (\i. ring_mul L (u4 i) (ITER i f x))))) = ring_0 L)
        ==> ring_add L
             (ring_add L (ring_mul L c1 (u1 0)) (ring_mul L c2 (u2 0)))
             (ring_add L (ring_mul L c3 (u3 0)) (ring_mul L c4 (u4 0))) =
            ring_0 L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:C ring`; `f:C->C`; `n:num`;
    `\i:num. ring_add L
       (ring_add L (ring_mul L c1 ((u1:num->C) i))
                   (ring_mul L c2 ((u2:num->C) i)))
       (ring_add L (ring_mul L c3 ((u3:num->C) i))
                   (ring_mul L c4 ((u4:num->C) i)))`]
   RING_HOMOMORPHISM_ITER_INDEPENDENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `!i. ITER i (f:C->C) x IN ring_carrier L` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `L:C ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL; RING_ADD;
               RING_SUM_ADD; RING_SUM_LMUL; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `!c (t:num->C). c IN ring_carrier L /\ (!a. t a IN ring_carrier L)
        ==> ring_mul L c (ring_sum L {i | i < n} t) =
            ring_sum L {i | i < n} (\a. ring_mul L c (t a))`
  (LABEL_TAC "lm") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:num->C) (t:num->C).
        (!a. s a IN ring_carrier L) /\ (!a. t a IN ring_carrier L)
        ==> ring_add L (ring_sum L {i | i < n} s) (ring_sum L {i | i < n} t) =
            ring_sum L {i | i < n} (\a. ring_add L (s a) (t a))`
  (LABEL_TAC "la") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "la" MATCH_MP_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

(* The scalar form. For eight sequences p11 .. q22 with (p11,p12,p21,p22) 0  *)
(* the identity matrix and (q11,q12,q21,q22) 0 a matrix with nonzero         *)
(* discriminant, the determinant of the matrix of twisted sums               *)
(* sum_i p_jk i * f^i(a) + sum_i q_jk i * f^i(b) is nonzero for some a, b.   *)
(* Proof: if it vanished for all a, b, the polar form of the determinant     *)
(* would vanish, and the independence of the iterates of f (four times)      *)
(* would give 1 + 1 = 0 and q11 0 + q22 0 = 0, hence discriminant 0.         *)
(* (Generated text.)                                                         *)

let ORBG_POINCARE_FORM_NONZERO = prove
 (`!(L:C ring) (f:C->C) (n:num) (p11:num->C) (p12:num->C) (p21:num->C)
   (p22:num->C) (q11:num->C) (q12:num->C) (q21:num->C) (q22:num->C). field L /\
   ring_homomorphism(L,L) f /\ 0 < n /\ (!i j. i < n /\ j < n /\ (!x. x IN
   ring_carrier L ==> ITER i f x = ITER j f x) ==> i = j) /\ (!i. p11 i IN
   ring_carrier L) /\ (!i. p12 i IN ring_carrier L) /\ (!i. p21 i IN
   ring_carrier L) /\ (!i. p22 i IN ring_carrier L) /\ (!i. q11 i IN
   ring_carrier L) /\ (!i. q12 i IN ring_carrier L) /\ (!i. q21 i IN
   ring_carrier L) /\ (!i. q22 i IN ring_carrier L) /\ p11 0 = ring_1 L /\ p12
   0 = ring_0 L /\ p21 0 = ring_0 L /\ p22 0 = ring_1 L /\ ~(ring_sub L
   (ring_pow L (ring_add L (q11 0) (q22 0)) 2) (ring_mul L (ring_of_num L 4)
   (ring_sub L (ring_mul L (q11 0) (q22 0)) (ring_mul L (q12 0) (q21 0)))) =
   ring_0 L) ==> ?a b. a IN ring_carrier L /\ b IN ring_carrier L /\ ~(ring_sub
   L (ring_mul L (ring_add L (ring_sum L {i | i < n} (\i. ring_mul L
   ((p11:num->C) i) (ITER i (f:C->C) a))) (ring_sum L {i | i < n} (\i. ring_mul
   L ((q11:num->C) i) (ITER i (f:C->C) b)))) (ring_add L (ring_sum L {i | i <
   n} (\i. ring_mul L ((p22:num->C) i) (ITER i (f:C->C) a))) (ring_sum L {i | i
   < n} (\i. ring_mul L ((q22:num->C) i) (ITER i (f:C->C) b))))) (ring_mul L
   (ring_add L (ring_sum L {i | i < n} (\i. ring_mul L ((p12:num->C) i) (ITER i
   (f:C->C) a))) (ring_sum L {i | i < n} (\i. ring_mul L ((q12:num->C) i) (ITER
   i (f:C->C) b)))) (ring_add L (ring_sum L {i | i < n} (\i. ring_mul L
   ((p21:num->C) i) (ITER i (f:C->C) a))) (ring_sum L {i | i < n} (\i. ring_mul
   L ((q21:num->C) i) (ITER i (f:C->C) b))))) = ring_0 L)`,
  let polar_a = prove
   (`!(r:A ring) x11 x12 x21 x22 y11 y12 y21 y22.
        x11 IN ring_carrier r /\ x12 IN ring_carrier r /\
        x21 IN ring_carrier r /\ x22 IN ring_carrier r /\
        y11 IN ring_carrier r /\ y12 IN ring_carrier r /\
        y21 IN ring_carrier r /\ y22 IN ring_carrier r /\
        ring_sub r
          (ring_mul r (ring_add r x11 (ring_0 r))
                      (ring_add r x22 (ring_0 r)))
          (ring_mul r (ring_add r x12 (ring_0 r))
                      (ring_add r x21 (ring_0 r))) = ring_0 r /\
        ring_sub r
          (ring_mul r (ring_add r y11 (ring_0 r))
                      (ring_add r y22 (ring_0 r)))
          (ring_mul r (ring_add r y12 (ring_0 r))
                      (ring_add r y21 (ring_0 r))) = ring_0 r /\
        ring_sub r
          (ring_mul r (ring_add r (ring_add r x11 y11) (ring_0 r))
                      (ring_add r (ring_add r x22 y22) (ring_0 r)))
          (ring_mul r (ring_add r (ring_add r x12 y12) (ring_0 r))
                      (ring_add r (ring_add r x21 y21) (ring_0 r))) =
        ring_0 r
        ==> ring_add r
              (ring_add r (ring_mul r y22 x11) (ring_mul r y11 x22))
              (ring_add r (ring_mul r (ring_neg r y21) x12)
                          (ring_mul r (ring_neg r y12) x21)) = ring_0 r`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and polar_b = prove
   (`!(r:A ring) x11 x12 x21 x22 y11 y12 y21 y22.
        x11 IN ring_carrier r /\ x12 IN ring_carrier r /\
        x21 IN ring_carrier r /\ x22 IN ring_carrier r /\
        y11 IN ring_carrier r /\ y12 IN ring_carrier r /\
        y21 IN ring_carrier r /\ y22 IN ring_carrier r /\
        ring_sub r
          (ring_mul r (ring_add r x11 (ring_0 r))
                      (ring_add r x22 (ring_0 r)))
          (ring_mul r (ring_add r x12 (ring_0 r))
                      (ring_add r x21 (ring_0 r))) = ring_0 r /\
        ring_sub r
          (ring_mul r (ring_add r (ring_0 r) y11)
                      (ring_add r (ring_0 r) y22))
          (ring_mul r (ring_add r (ring_0 r) y12)
                      (ring_add r (ring_0 r) y21)) = ring_0 r /\
        ring_sub r
          (ring_mul r (ring_add r x11 y11) (ring_add r x22 y22))
          (ring_mul r (ring_add r x12 y12) (ring_add r x21 y21)) =
        ring_0 r
        ==> ring_add r
              (ring_add r (ring_mul r y22 x11) (ring_mul r y11 x22))
              (ring_add r (ring_mul r (ring_neg r y21) x12)
                          (ring_mul r (ring_neg r y12) x21)) = ring_0 r`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and disc_0 = prove
   (`!(r:A ring) t11 t12 t21 t22.
        t11 IN ring_carrier r /\ t12 IN ring_carrier r /\
        t21 IN ring_carrier r /\ t22 IN ring_carrier r /\
        ring_add r (ring_1 r) (ring_1 r) = ring_0 r /\
        ring_add r t22 t11 = ring_0 r
        ==> ring_sub r (ring_pow r (ring_add r t11 t22) 2)
              (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r t11 t22) (ring_mul r t12 t21))) =
            ring_0 r`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num r 4:A = ring_0 r` SUBST1_TAC THENL
     [SUBST1_TAC(ARITH_RULE `(4:num) = (1 + 1) + (1 + 1)`) THEN
      REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_0];
      ALL_TAC] THEN
    UNDISCH_THEN `ring_add r (ring_1 r) (ring_1 r):A = ring_0 r`
     (K ALL_TAC) THEN
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REFUTE_THEN(LABEL_TAC "H0" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ q /\ ~r) <=> p /\ q ==> r`]) THEN
  (* the eight twisted sums vanish at 0 and are additive *)
  MAP_EVERY (fun u ->
    MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; u] RING_SUM_ITER_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`p11:num->C`; `p12:num->C`; `p21:num->C`; `p22:num->C`;
    `q11:num->C`; `q12:num->C`; `q21:num->C`; `q22:num->C`] THEN
  (* the polar form on (a,0), (a',0) *)
  SUBGOAL_THEN
   `!a a'. a IN ring_carrier L /\ a' IN ring_carrier L ==> ring_add L (ring_add
    L (ring_mul L (ring_sum L {i | i < n} (\i. ring_mul L ((p22:num->C) i)
    (ITER i (f:C->C) a'))) (ring_sum L {i | i < n} (\i. ring_mul L
    ((p11:num->C) i) (ITER i (f:C->C) a)))) (ring_mul L (ring_sum L {i | i < n}
    (\i. ring_mul L ((p11:num->C) i) (ITER i (f:C->C) a'))) (ring_sum L {i | i
    < n} (\i. ring_mul L ((p22:num->C) i) (ITER i (f:C->C) a))))) (ring_add L
    (ring_mul L (ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L
    ((p21:num->C) i) (ITER i (f:C->C) a')))) (ring_sum L {i | i < n} (\i.
    ring_mul L ((p12:num->C) i) (ITER i (f:C->C) a)))) (ring_mul L (ring_neg L
    (ring_sum L {i | i < n} (\i. ring_mul L ((p12:num->C) i) (ITER i (f:C->C)
    a')))) (ring_sum L {i | i < n} (\i. ring_mul L ((p21:num->C) i) (ITER i
    (f:C->C) a))))) = ring_0 L`
  (LABEL_TAC "P1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC polar_a THEN
    REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
     [REMOVE_THEN "H0" (MP_TAC o SPECL [`a:C`; `ring_0 L:C`]) THEN
      ASM_REWRITE_TAC[RING_0];
      REMOVE_THEN "H0" (MP_TAC o SPECL [`a':C`; `ring_0 L:C`]) THEN
      ASM_REWRITE_TAC[RING_0];
      REMOVE_THEN "H0" (MP_TAC o SPECL
       [`ring_add L a a':C`; `ring_0 L:C`]) THEN
      ASM_SIMP_TAC[RING_0; RING_ADD]];
    ALL_TAC] THEN
  (* the polar form on (a,0), (0,b') *)
  SUBGOAL_THEN
   `!a b'. a IN ring_carrier L /\ b' IN ring_carrier L ==> ring_add L (ring_add
    L (ring_mul L (ring_sum L {i | i < n} (\i. ring_mul L ((q22:num->C) i)
    (ITER i (f:C->C) b'))) (ring_sum L {i | i < n} (\i. ring_mul L
    ((p11:num->C) i) (ITER i (f:C->C) a)))) (ring_mul L (ring_sum L {i | i < n}
    (\i. ring_mul L ((q11:num->C) i) (ITER i (f:C->C) b'))) (ring_sum L {i | i
    < n} (\i. ring_mul L ((p22:num->C) i) (ITER i (f:C->C) a))))) (ring_add L
    (ring_mul L (ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L
    ((q21:num->C) i) (ITER i (f:C->C) b')))) (ring_sum L {i | i < n} (\i.
    ring_mul L ((p12:num->C) i) (ITER i (f:C->C) a)))) (ring_mul L (ring_neg L
    (ring_sum L {i | i < n} (\i. ring_mul L ((q12:num->C) i) (ITER i (f:C->C)
    b')))) (ring_sum L {i | i < n} (\i. ring_mul L ((p21:num->C) i) (ITER i
    (f:C->C) a))))) = ring_0 L`
  (LABEL_TAC "P2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC polar_b THEN
    REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
     [REMOVE_THEN "H0" (MP_TAC o SPECL [`a:C`; `ring_0 L:C`]) THEN
      ASM_REWRITE_TAC[RING_0];
      REMOVE_THEN "H0" (MP_TAC o SPECL [`ring_0 L:C`; `b':C`]) THEN
      ASM_REWRITE_TAC[RING_0];
      REMOVE_THEN "H0" (MP_TAC o SPECL [`a:C`; `b':C`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "H0" (K ALL_TAC) THEN
  (* independence in a: the trace of the sums of the p vanishes *)
  SUBGOAL_THEN
   `!a'. a' IN ring_carrier L ==> ring_add L (ring_sum L {i | i < n} (\i.
    ring_mul L ((p22:num->C) i) (ITER i (f:C->C) a'))) (ring_sum L {i | i < n}
    (\i. ring_mul L ((p11:num->C) i) (ITER i (f:C->C) a'))) = ring_0 L`
  ASSUME_TAC THENL
   [X_GEN_TAC `a':C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:C ring`; `f:C->C`; `n:num`;
      `ring_sum L {i | i < n} (\i. ring_mul L ((p22:num->C) i) (ITER i (f:C->C)
       a'))`;
      `ring_sum L {i | i < n} (\i. ring_mul L ((p11:num->C) i) (ITER i (f:C->C)
       a'))`;
      `ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L ((p21:num->C) i)
       (ITER i (f:C->C) a')))`;
      `ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L ((p12:num->C) i)
       (ITER i (f:C->C) a')))`;
      `p11:num->C`; `p22:num->C`; `p12:num->C`; `p21:num->C`]
     RING_HOMOMORPHISM_ITER_INDEPENDENT_4) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM] THEN SIMP_TAC[RING_NEG; RING_SUM] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "P1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_SUM;
               RING_NEG; RING_ADD; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add L (ring_1 L) (ring_1 L):C = ring_0 L` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL
     [`L:C ring`; `f:C->C`; `n:num`; `ring_1 L:C`; `ring_1 L:C`;
      `p22:num->C`; `p11:num->C`] RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_SUM];
      ASM_SIMP_TAC[RING_MUL_LID; RING_1]];
    ALL_TAC] THEN
  (* independence in a: the trace of the sums of the q vanishes *)
  SUBGOAL_THEN
   `!b'. b' IN ring_carrier L ==> ring_add L (ring_sum L {i | i < n} (\i.
    ring_mul L ((q22:num->C) i) (ITER i (f:C->C) b'))) (ring_sum L {i | i < n}
    (\i. ring_mul L ((q11:num->C) i) (ITER i (f:C->C) b'))) = ring_0 L`
  ASSUME_TAC THENL
   [X_GEN_TAC `b':C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:C ring`; `f:C->C`; `n:num`;
      `ring_sum L {i | i < n} (\i. ring_mul L ((q22:num->C) i) (ITER i (f:C->C)
       b'))`;
      `ring_sum L {i | i < n} (\i. ring_mul L ((q11:num->C) i) (ITER i (f:C->C)
       b'))`;
      `ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L ((q21:num->C) i)
       (ITER i (f:C->C) b')))`;
      `ring_neg L (ring_sum L {i | i < n} (\i. ring_mul L ((q12:num->C) i)
       (ITER i (f:C->C) b')))`;
      `p11:num->C`; `p22:num->C`; `p12:num->C`; `p21:num->C`]
     RING_HOMOMORPHISM_ITER_INDEPENDENT_4) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM] THEN SIMP_TAC[RING_NEG; RING_SUM] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "P2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_SUM;
               RING_NEG; RING_ADD; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add L ((q22:num->C) 0) (q11 0) = ring_0 L` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL
     [`L:C ring`; `f:C->C`; `n:num`; `ring_1 L:C`; `ring_1 L:C`;
      `q22:num->C`; `q11:num->C`] RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_SUM];
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC disc_0 THEN ASM_REWRITE_TAC[]);;

(* The matrix form: P 0 the identity, Q 0 with nonzero discriminant.         *)

let RING_MATRIX_DET_ADD_2 = prove
 (`!(r:A ring) (m1:A^2^2) (m2:A^2^2).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_det r (ring_matrix_add r m1 m2) =
            ring_sub r
             (ring_mul r (ring_add r (m1$1$1) (m2$1$1))
                         (ring_add r (m1$2$2) (m2$2$2)))
             (ring_mul r (ring_add r (m1$1$2) (m2$1$2))
                         (ring_add r (m1$2$1) (m2$2$1)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_ADD] THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2; ARITH]);;

let ORBG_POINCARE_DET_NONZERO = prove
 (`!(L:C ring) (f:C->C) (n:num) (P:num->C^2^2) (Q:num->C^2^2).
     field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
     (!i j. i < n /\ j < n /\
            (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
            ==> i = j) /\
     (!i. ring_matrix L (P i)) /\ (!i. ring_matrix L (Q i)) /\
     P 0 = ring_matrix_1 L /\
     ~(ring_sub L (ring_pow L (ring_matrix_trace L (Q 0)) 2)
         (ring_mul L (ring_of_num L 4) (ring_matrix_det L (Q 0))) =
       ring_0 L)
     ==> ?a b. a IN ring_carrier L /\ b IN ring_carrier L /\
               ~(ring_matrix_det L
                   (ring_matrix_add L
                      ((lambda j k. ring_sum L {i | i < n}
                           (\i. ring_mul L ((P i)$j$k) (ITER i f a))):C^2^2)
                      ((lambda j k. ring_sum L {i | i < n}
                           (\i. ring_mul L ((Q i)$j$k) (ITER i f b))):C^2^2)) =
                 ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!ms:num->C^2^2. (!i. ring_matrix L (ms i))
        ==> (!i. (ms i)$1$1 IN ring_carrier L) /\
            (!i. (ms i)$1$2 IN ring_carrier L) /\
            (!i. (ms i)$2$1 IN ring_carrier L) /\
            (!i. (ms i)$2$2 IN ring_carrier L)`
  (fun th -> MP_TAC(SPEC `P:num->C^2^2` th) THEN
             MP_TAC(SPEC `Q:num->C^2^2` th)) THENL
   [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN GEN_TAC THEN
                         MATCH_MP_TAC th THEN ARITH_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`L:C ring`; `f:C->C`; `n:num`;
    `\i. ((P:num->C^2^2) i)$1$1`; `\i. ((P:num->C^2^2) i)$1$2`;
    `\i. ((P:num->C^2^2) i)$2$1`; `\i. ((P:num->C^2^2) i)$2$2`;
    `\i. ((Q:num->C^2^2) i)$1$1`; `\i. ((Q:num->C^2^2) i)$1$2`;
    `\i. ((Q:num->C^2^2) i)$2$1`; `\i. ((Q:num->C^2^2) i)$2$2`]
   ORBG_POINCARE_FORM_NONZERO) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:C` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:C` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_DET_ADD_2 (lhand w))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Rotation of twisted sums (the pattern of LFS_H90_COLUMN in                *)
(* FLT/lattice_twisted_count.ml, with coefficients on both sides).           *)
(* ------------------------------------------------------------------------- *)

(* linearity of sums over {i | i < n}, in the shape needed below *)

let ORBG_SUM_BILINEAR_4 = prove
 (`!(R:D ring) (n:num) a1 a2 b1 b2
    (y1:num->D) (y2:num->D) (y3:num->D) (y4:num->D).
      a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
      b1 IN ring_carrier R /\ b2 IN ring_carrier R /\
      (!i. y1 i IN ring_carrier R) /\ (!i. y2 i IN ring_carrier R) /\
      (!i. y3 i IN ring_carrier R) /\ (!i. y4 i IN ring_carrier R)
      ==> ring_add R
           (ring_mul R a1
             (ring_add R
               (ring_mul R (ring_sum R {i | i < n} y1) b1)
               (ring_mul R (ring_sum R {i | i < n} y2) b2)))
           (ring_mul R a2
             (ring_add R
               (ring_mul R (ring_sum R {i | i < n} y3) b1)
               (ring_mul R (ring_sum R {i | i < n} y4) b2))) =
          ring_sum R {i | i < n}
           (\i. ring_add R
                 (ring_mul R a1
                   (ring_add R (ring_mul R (y1 i) b1) (ring_mul R (y2 i) b2)))
                 (ring_mul R a2
                   (ring_add R (ring_mul R (y3 i) b1)
                               (ring_mul R (y4 i) b2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c (t:num->D). c IN ring_carrier R /\ (!a. t a IN ring_carrier R)
        ==> ring_mul R (ring_sum R {i | i < n} t) c =
            ring_sum R {i | i < n} (\a. ring_mul R (t a) c)`
  (LABEL_TAC "rm") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_RMUL THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (t:num->D). c IN ring_carrier R /\ (!a. t a IN ring_carrier R)
        ==> ring_mul R c (ring_sum R {i | i < n} t) =
            ring_sum R {i | i < n} (\a. ring_mul R c (t a))`
  (LABEL_TAC "lm") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v1:num->D) (v2:num->D).
        (!a. v1 a IN ring_carrier R) /\ (!a. v2 a IN ring_carrier R)
        ==> ring_add R (ring_sum R {i | i < n} v1)
                       (ring_sum R {i | i < n} v2) =
            ring_sum R {i | i < n} (\a. ring_add R (v1 a) (v2 a))`
  (LABEL_TAC "la") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
  USE_THEN "la" MATCH_MP_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

let ORBG_ITER_SUM_ROTATE = prove
 (`!(R:D ring) (s:D->D) (n:num) (z:D) (a1:D) (a2:D) (b1:D) (b2:D)
    (t:num->D) (u11:num->D) (u12:num->D) (u21:num->D) (u22:num->D).
      ring_homomorphism(R,R) s /\
      (!x. x IN ring_carrier R ==> ITER n s x = x) /\
      z IN ring_carrier R /\
      a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
      b1 IN ring_carrier R /\ b2 IN ring_carrier R /\
      (!i. t i IN ring_carrier R) /\
      (!i. u11 i IN ring_carrier R) /\ (!i. u12 i IN ring_carrier R) /\
      (!i. u21 i IN ring_carrier R) /\ (!i. u22 i IN ring_carrier R) /\
      (!i. t(SUC i) =
           ring_add R
            (ring_mul R a1
              (ring_add R (ring_mul R (s(u11 i)) b1)
                          (ring_mul R (s(u12 i)) b2)))
            (ring_mul R a2
              (ring_add R (ring_mul R (s(u21 i)) b1)
                          (ring_mul R (s(u22 i)) b2)))) /\
      t n = t 0
      ==> ring_add R
           (ring_mul R a1
             (ring_add R
               (ring_mul R
                 (s(ring_sum R {i | i < n}
                      (\i. ring_mul R (u11 i) (ITER i s z)))) b1)
               (ring_mul R
                 (s(ring_sum R {i | i < n}
                      (\i. ring_mul R (u12 i) (ITER i s z)))) b2)))
           (ring_mul R a2
             (ring_add R
               (ring_mul R
                 (s(ring_sum R {i | i < n}
                      (\i. ring_mul R (u21 i) (ITER i s z)))) b1)
               (ring_mul R
                 (s(ring_sum R {i | i < n}
                      (\i. ring_mul R (u22 i) (ITER i s z)))) b2))) =
          ring_sum R {i | i < n} (\i. ring_mul R (t i) (ITER i s z))`,
  let pw = prove
   (`!(r:A ring) a1 a2 b1 b2 x1 x2 x3 x4 w.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        x3 IN ring_carrier r /\ x4 IN ring_carrier r /\
        w IN ring_carrier r
        ==> ring_mul r
             (ring_add r
               (ring_mul r a1
                 (ring_add r (ring_mul r x1 b1) (ring_mul r x2 b2)))
               (ring_mul r a2
                 (ring_add r (ring_mul r x3 b1) (ring_mul r x4 b2)))) w =
            ring_add r
             (ring_mul r a1
               (ring_add r (ring_mul r (ring_mul r x1 w) b1)
                           (ring_mul r (ring_mul r x2 w) b2)))
             (ring_mul r a2
               (ring_add r (ring_mul r (ring_mul r x3 w) b1)
                           (ring_mul r (ring_mul r x4 w) b2)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN ring_carrier R ==> (s:D->D) y IN ring_carrier R`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(R,R) (s:D->D)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ITER i (s:D->D) z IN ring_carrier R` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:num->D. (!i. v i IN ring_carrier R)
       ==> (s:D->D)(ring_sum R {i | i < n}
                     (\i. ring_mul R (v i) (ITER i s z))) =
           ring_sum R {i | i < n}
             (\i. ring_mul R (s(v i)) (ITER (SUC i) s z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM
                  (ASSUME `ring_homomorphism(R,R) (s:D->D)`);
                 RING_MUL; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,R) (s:D->D)`); ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. (s:D->D)((u11:num->D) i) IN ring_carrier R) /\
    (!i. s((u12:num->D) i) IN ring_carrier R) /\
    (!i. s((u21:num->D) i) IN ring_carrier R) /\
    (!i. s((u22:num->D) i) IN ring_carrier R) /\
    (!i. ITER (SUC i) s z IN ring_carrier R)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:D ring`;
                 `\i. ring_mul R ((t:num->D) i) (ITER i (s:D->D) z)`;
                 `n:num`] RING_SUM_LT_ROTATE) THEN
  ANTS_TAC THENL [BETA_TAC THEN ASM_SIMP_TAC[RING_MUL; ITER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`R:D ring`; `n:num`; `a1:D`; `a2:D`; `b1:D`; `b2:D`;
    `\i. ring_mul R ((s:D->D) ((u11:num->D) i)) (ITER (SUC i) s z)`;
    `\i. ring_mul R ((s:D->D) ((u12:num->D) i)) (ITER (SUC i) s z)`;
    `\i. ring_mul R ((s:D->D) ((u21:num->D) i)) (ITER (SUC i) s z)`;
    `\i. ring_mul R ((s:D->D) ((u22:num->D) i)) (ITER (SUC i) s z)`]
   ORBG_SUM_BILINEAR_4) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC pw THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entries of d * (s(x) * mi) for 2 x 2 matrices (s applied entrywise),  *)
(* and the Poincare series: if P (SUC i) = d * (s(P i) * mi) and P n = P 0   *)
(* and the n-th iterate of s is the identity, the matrix of the twisted sums *)
(* sum_(i<n) (P i)_jk s^i(z) is fixed by e |-> d * (s(e) * mi).              *)
(* (Generated text.)                                                         *)
(* ------------------------------------------------------------------------- *)

let ORBG_TWISTED_CONJ_ENTRIES = prove
 (`!(R:D ring) (s:D->D) (d:D^2^2) (xm:D^2^2) (mi:D^2^2). ring_homomorphism(R,R)
   s /\ ring_matrix R d /\ ring_matrix R xm /\ ring_matrix R mi ==>
   (ring_matrix_mul R d (ring_matrix_mul R (ring_matrix_map s xm) mi))$1$1 =
   ring_add R (ring_mul R ((d:D^2^2)$1$1) (ring_add R (ring_mul R ((s:D->D)
   ((xm:D^2^2)$1$1)) ((mi:D^2^2)$1$1)) (ring_mul R (s ((xm:D^2^2)$1$2))
   (mi$2$1)))) (ring_mul R (d$1$2) (ring_add R (ring_mul R (s ((xm:D^2^2)$2$1))
   (mi$1$1)) (ring_mul R (s ((xm:D^2^2)$2$2)) (mi$2$1)))) /\ (ring_matrix_mul R
   d (ring_matrix_mul R (ring_matrix_map s xm) mi))$1$2 = ring_add R (ring_mul
   R ((d:D^2^2)$1$1) (ring_add R (ring_mul R ((s:D->D) ((xm:D^2^2)$1$1))
   ((mi:D^2^2)$1$2)) (ring_mul R (s ((xm:D^2^2)$1$2)) (mi$2$2)))) (ring_mul R
   (d$1$2) (ring_add R (ring_mul R (s ((xm:D^2^2)$2$1)) (mi$1$2)) (ring_mul R
   (s ((xm:D^2^2)$2$2)) (mi$2$2)))) /\ (ring_matrix_mul R d (ring_matrix_mul R
   (ring_matrix_map s xm) mi))$2$1 = ring_add R (ring_mul R ((d:D^2^2)$2$1)
   (ring_add R (ring_mul R ((s:D->D) ((xm:D^2^2)$1$1)) ((mi:D^2^2)$1$1))
   (ring_mul R (s ((xm:D^2^2)$1$2)) (mi$2$1)))) (ring_mul R (d$2$2) (ring_add R
   (ring_mul R (s ((xm:D^2^2)$2$1)) (mi$1$1)) (ring_mul R (s ((xm:D^2^2)$2$2))
   (mi$2$1)))) /\ (ring_matrix_mul R d (ring_matrix_mul R (ring_matrix_map s
   xm) mi))$2$2 = ring_add R (ring_mul R ((d:D^2^2)$2$1) (ring_add R (ring_mul
   R ((s:D->D) ((xm:D^2^2)$1$1)) ((mi:D^2^2)$1$2)) (ring_mul R (s
   ((xm:D^2^2)$1$2)) (mi$2$2)))) (ring_mul R (d$2$2) (ring_add R (ring_mul R (s
   ((xm:D^2^2)$2$1)) (mi$1$2)) (ring_mul R (s ((xm:D^2^2)$2$2)) (mi$2$2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:D->D) (xm:D^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_MUL] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]);;

let ORBG_POINCARE_FIXED = prove
 (`!(R:D ring) (s:D->D) (n:num) (d:D^2^2) (mi:D^2^2) (P:num->D^2^2) (z:D).
   ring_homomorphism(R,R) s /\ (!x. x IN ring_carrier R ==> ITER n s x = x) /\
   ring_matrix R d /\ ring_matrix R mi /\ (!i. ring_matrix R (P i)) /\ (!i.
   P(SUC i) = ring_matrix_mul R d (ring_matrix_mul R (ring_matrix_map s (P i))
   mi)) /\ P n = P 0 /\ z IN ring_carrier R ==> ring_matrix_mul R d
   (ring_matrix_mul R (ring_matrix_map s ((lambda j k. ring_sum R {i | i < n}
   (\i. ring_mul R (((P:num->D^2^2) i)$j$k) (ITER i (s:D->D) z))):D^2^2)) mi) =
   (lambda j k. ring_sum R {i | i < n} (\i. ring_mul R (((P:num->D^2^2) i)$j$k)
   (ITER i (s:D->D) z))):D^2^2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:D^2^2. ring_matrix R w
        ==> w$1$1 IN ring_carrier R /\ w$1$2 IN ring_carrier R /\
            w$2$1 IN ring_carrier R /\ w$2$2 IN ring_carrier R`
  (LABEL_TAC "ent") THENL
   [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ARITH_TAC);
    ALL_TAC] THEN
  (* the recurrence, entry by entry *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))))) THEN
  DISCH_THEN(fun rc ->
    SUBGOAL_THEN
     `!i. ((P:num->D^2^2) (SUC i))$1$1 = ring_add R (ring_mul R ((d:D^2^2)$1$1)
     (ring_add R (ring_mul R ((s:D->D) ((P i)$1$1)) ((mi:D^2^2)$1$1)) (ring_mul
     R (s ((P i)$1$2)) (mi$2$1)))) (ring_mul R (d$1$2) (ring_add R (ring_mul R
     (s ((P i)$2$1)) (mi$1$1)) (ring_mul R (s ((P i)$2$2)) (mi$2$1)))) /\
     ((P:num->D^2^2) (SUC i))$1$2 = ring_add R (ring_mul R ((d:D^2^2)$1$1)
     (ring_add R (ring_mul R ((s:D->D) ((P i)$1$1)) ((mi:D^2^2)$1$2)) (ring_mul
     R (s ((P i)$1$2)) (mi$2$2)))) (ring_mul R (d$1$2) (ring_add R (ring_mul R
     (s ((P i)$2$1)) (mi$1$2)) (ring_mul R (s ((P i)$2$2)) (mi$2$2)))) /\
     ((P:num->D^2^2) (SUC i))$2$1 = ring_add R (ring_mul R ((d:D^2^2)$2$1)
     (ring_add R (ring_mul R ((s:D->D) ((P i)$1$1)) ((mi:D^2^2)$1$1)) (ring_mul
     R (s ((P i)$1$2)) (mi$2$1)))) (ring_mul R (d$2$2) (ring_add R (ring_mul R
     (s ((P i)$2$1)) (mi$1$1)) (ring_mul R (s ((P i)$2$2)) (mi$2$1)))) /\
     ((P:num->D^2^2) (SUC i))$2$2 = ring_add R (ring_mul R ((d:D^2^2)$2$1)
     (ring_add R (ring_mul R ((s:D->D) ((P i)$1$1)) ((mi:D^2^2)$1$2)) (ring_mul
     R (s ((P i)$1$2)) (mi$2$2)))) (ring_mul R (d$2$2) (ring_add R (ring_mul R
     (s ((P i)$2$1)) (mi$1$2)) (ring_mul R (s ((P i)$2$2)) (mi$2$2))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[rc] THEN
      MATCH_MP_TAC ORBG_TWISTED_CONJ_ENTRIES THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `!i. ((P:num->D^2^2) i)$1$1 IN ring_carrier R /\
        (P i)$1$2 IN ring_carrier R /\
        (P i)$2$1 IN ring_carrier R /\
        (P i)$2$2 IN ring_carrier R`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ent" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `ring_matrix R (d:D^2^2)`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `ring_matrix R (mi:D^2^2)`))) THEN
  ABBREV_TAC
   `em:D^2^2 = lambda j k. ring_sum R {i | i < n} (\i. ring_mul R
    (((P:num->D^2^2) i)$j$k) (ITER i (s:D->D) z))` THEN
  SUBGOAL_THEN
   `(em:D^2^2)$1$1 = ring_sum R {i | i < n} (\i. ring_mul R (((P:num->D^2^2)
    i)$1$1) (ITER i (s:D->D) z)) /\ (em:D^2^2)$1$2 = ring_sum R {i | i < n}
    (\i. ring_mul R (((P:num->D^2^2) i)$1$2) (ITER i (s:D->D) z)) /\
    (em:D^2^2)$2$1 = ring_sum R {i | i < n} (\i. ring_mul R (((P:num->D^2^2)
    i)$2$1) (ITER i (s:D->D) z)) /\ (em:D^2^2)$2$2 = ring_sum R {i | i < n}
    (\i. ring_mul R (((P:num->D^2^2) i)$2$2) (ITER i (s:D->D) z))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "em" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (em:D^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "em" THEN REWRITE_TAC[ring_matrix] THEN
    SIMP_TAC[LAMBDA_BETA; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  MP_TAC(ISPECL [`R:D ring`; `s:D->D`; `d:D^2^2`; `em:D^2^2`; `mi:D^2^2`]
    ORBG_TWISTED_CONJ_ENTRIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`R:D ring`; `s:D->D`; `n:num`; `z:D`;
      `(d:D^2^2)$1$1`; `(d:D^2^2)$1$2`;
      `(mi:D^2^2)$1$1`; `(mi:D^2^2)$2$1`;
      `\i. ((P:num->D^2^2) i)$1$1`;
      `\i. ((P:num->D^2^2) i)$1$1`; `\i. ((P:num->D^2^2) i)$1$2`;
      `\i. ((P:num->D^2^2) i)$2$1`; `\i. ((P:num->D^2^2) i)$2$2`]
     ORBG_ITER_SUM_ROTATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`R:D ring`; `s:D->D`; `n:num`; `z:D`;
      `(d:D^2^2)$1$1`; `(d:D^2^2)$1$2`;
      `(mi:D^2^2)$1$2`; `(mi:D^2^2)$2$2`;
      `\i. ((P:num->D^2^2) i)$1$2`;
      `\i. ((P:num->D^2^2) i)$1$1`; `\i. ((P:num->D^2^2) i)$1$2`;
      `\i. ((P:num->D^2^2) i)$2$1`; `\i. ((P:num->D^2^2) i)$2$2`]
     ORBG_ITER_SUM_ROTATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`R:D ring`; `s:D->D`; `n:num`; `z:D`;
      `(d:D^2^2)$2$1`; `(d:D^2^2)$2$2`;
      `(mi:D^2^2)$1$1`; `(mi:D^2^2)$2$1`;
      `\i. ((P:num->D^2^2) i)$2$1`;
      `\i. ((P:num->D^2^2) i)$1$1`; `\i. ((P:num->D^2^2) i)$1$2`;
      `\i. ((P:num->D^2^2) i)$2$1`; `\i. ((P:num->D^2^2) i)$2$2`]
     ORBG_ITER_SUM_ROTATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`R:D ring`; `s:D->D`; `n:num`; `z:D`;
      `(d:D^2^2)$2$1`; `(d:D^2^2)$2$2`;
      `(mi:D^2^2)$1$2`; `(mi:D^2^2)$2$2`;
      `\i. ((P:num->D^2^2) i)$2$2`;
      `\i. ((P:num->D^2^2) i)$1$1`; `\i. ((P:num->D^2^2) i)$1$2`;
      `\i. ((P:num->D^2^2) i)$2$1`; `\i. ((P:num->D^2^2) i)$2$2`]
     ORBG_ITER_SUM_ROTATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of a Poincare series along a ring homomorphism pr with          *)
(* f o pr = pr o s.                                                          *)
(* ------------------------------------------------------------------------- *)

let ORBG_POINCARE_MAP = prove
 (`!(R:D ring) (L:C ring) (pr:D->C) (s:D->D) (f:C->C) (n:num)
    (P:num->D^2^2) (z:D).
     ring_homomorphism(R,L) pr /\ ring_homomorphism(R,R) s /\
     (!x. x IN ring_carrier R ==> f(pr x) = pr(s x)) /\
     (!i. ring_matrix R (P i)) /\ z IN ring_carrier R
     ==> ring_matrix_map pr
           ((lambda j k. ring_sum R {i | i < n}
                (\i. ring_mul R ((P i)$j$k) (ITER i s z))):D^2^2) =
         (lambda j k. ring_sum L {i | i < n}
            (\i. ring_mul L ((ring_matrix_map pr (P i):C^2^2)$j$k)
                            (ITER i f (pr z))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (s:D->D) z IN ring_carrier R` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:D ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (pr:D->C)(ITER i (s:D->D) z) = ITER i (f:C->C) (pr z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ((P:num->D^2^2) i)$j$k IN ring_carrier R` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPEC `i:num`
     (ASSUME `!i. ring_matrix R ((P:num->D^2^2) i)`)) THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM
                (ASSUME `ring_homomorphism(R,L) (pr:D->C)`);
               RING_MUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(R,L) (pr:D->C)`)]);;

(* ------------------------------------------------------------------------- *)
(* Twisted conjugacy of elements with the same twisted norm ("Lang's         *)
(* theorem with Poincare series"). R is a ring with a residue map pr onto a  *)
(* field L that detects units, s an endomorphism of R whose n-th iterate is  *)
(* the identity, inducing f on L with pairwise different iterates f^i,       *)
(* i < n. If d, m in GL2(R) have the same twisted norm d s(d) .. s^(n-1)(d)  *)
(* and its discriminant is a unit, then e m = d s(e) for some e in GL2(R).   *)
(* Proof: with P i = N_i(d) N_i(m)^-1 and Q i = N_n(d) (P i), the matrices   *)
(* e = sum_i s^i(a) P_i + s^i(b) Q_i satisfy the equation for all a, b in R  *)
(* (ORBG_POINCARE_FIXED), and det e is a unit for suitable a, b because it   *)
(* is not zero in L (ORBG_POINCARE_DET_NONZERO). No completeness is used.    *)
(* ------------------------------------------------------------------------- *)

let GL2_TWISTED_CONJUGATE_SAME_NORM = prove
 (`!(R:D ring) (L:C ring) (pr:D->C) (s:D->D) (f:C->C) (n:num)
    (d:D^2^2) (m:D^2^2).
     field L /\ ring_homomorphism(R,L) pr /\
     IMAGE pr (ring_carrier R) = ring_carrier L /\
     (!x. x IN ring_carrier R /\ ~(pr x = ring_0 L) ==> ring_unit R x) /\
     ring_homomorphism(R,R) s /\ ring_homomorphism(L,L) f /\
     (!x. x IN ring_carrier R ==> f(pr x) = pr(s x)) /\
     0 < n /\
     (!x. x IN ring_carrier R ==> ITER n s x = x) /\
     (!i j. i < n /\ j < n /\
            (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
            ==> i = j) /\
     d IN group_carrier(general_linear_group R) /\
     m IN group_carrier(general_linear_group R) /\
     sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n m =
     sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d /\
     gl2_regular_semisimple R
       (sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d)
     ==> ?e. e IN group_carrier(general_linear_group R) /\
             ring_matrix_mul R e m =
             ring_matrix_mul R d (ring_matrix_map s e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = general_linear_group (R:D ring):(D^2^2)group` THEN
  MP_TAC(ISPECL [`R:D ring`; `R:D ring`; `s:D->D`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ABBREV_TAC
   `pd = \i. sigma_norm_pow G (ring_matrix_map (s:D->D)) i (d:D^2^2)` THEN
  ABBREV_TAC
   `pm = \i. sigma_norm_pow G (ring_matrix_map (s:D->D)) i (m:D^2^2)` THEN
  SUBGOAL_THEN
   `(!i. (pd:num->D^2^2) i IN group_carrier G) /\
    (!i. (pm:num->D^2^2) i IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pd"; "pm"] THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pd:num->D^2^2) 0 = group_id G /\ (pm:num->D^2^2) 0 = group_id G /\
    (!i. pd(SUC i) = group_mul G d (ring_matrix_map (s:D->D) (pd i))) /\
    (!i. pm(SUC i) = group_mul G m (ring_matrix_map s (pm i))) /\
    pm n = pd n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pd"; "pm"] THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[sigma_norm_pow];
    ALL_TAC] THEN
  (* d s(c) = c d for the common norm c = pd n *)
  SUBGOAL_THEN
   `group_mul G d (ring_matrix_map (s:D->D) ((pd:num->D^2^2) n)) =
    group_mul G (pd n) d`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:(D^2^2)group`; `ring_matrix_map (s:D->D):D^2^2->D^2^2`;
                   `n:num`; `d:D^2^2`] SIGMA_NORM_POW_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pd" THEN REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_ITER_FIXED THEN
    EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d:D^2^2) IN group_carrier G` THEN EXPAND_TAC "G" THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  (* the two families of the Poincare series *)
  ABBREV_TAC
   `pp1 = \i. group_mul G ((pd:num->D^2^2) i)
                (group_inv G ((pm:num->D^2^2) i))` THEN
  ABBREV_TAC
   `pp2 = \i. group_mul G ((pd:num->D^2^2) n) ((pp1:num->D^2^2) i)` THEN
  SUBGOAL_THEN
   `(!i. (pp1:num->D^2^2) i IN group_carrier G) /\
    (!i. (pp2:num->D^2^2) i IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "pp1"; DISCH_TAC THEN EXPAND_TAC "pp2"] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pp1:num->D^2^2) 0 = group_id G /\ pp1 n = pp1 0 /\
    (!i. pp1(SUC i) =
         group_mul G d
          (group_mul G (ring_matrix_map (s:D->D) (pp1 i)) (group_inv G m)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pp1" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
      ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
      X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN
       `ring_matrix_map (s:D->D)
          (group_mul G ((pd:num->D^2^2) i) (group_inv G ((pm:num->D^2^2) i))) =
        group_mul G (ring_matrix_map s (pd i))
                    (group_inv G (ring_matrix_map s (pm i)))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (s:D->D) ((pd:num->D^2^2) i) IN group_carrier G /\
        ring_matrix_map (s:D->D) ((pm:num->D^2^2) i) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pp2:num->D^2^2) 0 = (pd:num->D^2^2) n /\ pp2 n = pp2 0 /\
    (!i. pp2(SUC i) =
         group_mul G d
          (group_mul G (ring_matrix_map (s:D->D) (pp2 i)) (group_inv G m)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pp2" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:D->D)
        (group_mul G ((pd:num->D^2^2) n) ((pp1:num->D^2^2) i)) =
      group_mul G (ring_matrix_map s (pd n)) (ring_matrix_map s (pp1 i))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:D->D) ((pd:num->D^2^2) n) IN group_carrier G /\
      ring_matrix_map (s:D->D) ((pp1:num->D^2^2) i) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G ((pd:num->D^2^2) n) d)
        (group_mul G (ring_matrix_map (s:D->D) ((pp1:num->D^2^2) i))
                     (group_inv G m))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `group_mul G ((pd:num->D^2^2) n) (d:D^2^2)`)) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  (* in terms of matrices over R *)
  SUBGOAL_THEN
   `!w:D^2^2. w IN group_carrier G ==> ring_matrix R w`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G = ring_matrix_mul (R:D ring):D^2^2->D^2^2->D^2^2 /\
    group_inv G = ring_matrix_inv (R:D ring):D^2^2->D^2^2 /\
    group_id G = ring_matrix_1 (R:D ring):D^2^2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R (d:D^2^2) /\ ring_matrix R (m:D^2^2) /\
    ring_matrix R (ring_matrix_inv R (m:D^2^2)) /\
    ring_unit R (ring_matrix_det R (m:D^2^2)) /\
    (!i. ring_matrix R ((pp1:num->D^2^2) i)) /\
    (!i. ring_matrix R ((pp2:num->D^2^2) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_INV] THEN
    UNDISCH_TAC `(m:D^2^2) IN group_carrier G` THEN EXPAND_TAC "G" THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  (* the residue matrices and the choice of a, b *)
  MP_TAC(ISPECL
   [`L:C ring`; `f:C->C`; `n:num`;
    `\i. ring_matrix_map (pr:D->C) ((pp1:num->D^2^2) i):C^2^2`;
    `\i. ring_matrix_map (pr:D->C) ((pp2:num->D^2^2) i):C^2^2`]
   ORBG_POINCARE_DET_NONZERO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `pr:D->C`;
                     `(pd:num->D^2^2) n`]
                       GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        UNDISCH_TAC
         `gl2_regular_semisimple R
           (sigma_norm_pow G (ring_matrix_map (s:D->D)) n (d:D^2^2))` THEN
        EXPAND_TAC "pd" THEN REWRITE_TAC[];
        REWRITE_TAC[gl2_regular_semisimple] THEN
        ASM_SIMP_TAC[FIELD_UNIT]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?a0 b0. a0 IN ring_carrier R /\ b0 IN ring_carrier R /\
            (pr:D->C) a0 = a /\ pr b0 = b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:C) IN ring_carrier L` THEN
    UNDISCH_TAC `(b:C) IN ring_carrier L` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_carrier (L:C ring)`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && (rand(concl th) = `a:C` || rand(concl th) = `b:C`))))
  THEN
  ABBREV_TAC
   `e1m:D^2^2 = lambda j k. ring_sum R {i | i < n}
      (\i. ring_mul R (((pp1:num->D^2^2) i)$j$k) (ITER i (s:D->D) a0))` THEN
  ABBREV_TAC
   `e2m:D^2^2 = lambda j k. ring_sum R {i | i < n}
      (\i. ring_mul R (((pp2:num->D^2^2) i)$j$k) (ITER i (s:D->D) b0))` THEN
  SUBGOAL_THEN `ring_matrix R (e1m:D^2^2) /\ ring_matrix R (e2m:D^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1m"; "e2m"] THEN REWRITE_TAC[ring_matrix] THEN
    SIMP_TAC[LAMBDA_BETA; RING_SUM];
    ALL_TAC] THEN
  (* both parts are fixed by e |-> d s(e) m^-1 *)
  SUBGOAL_THEN
   `ring_matrix_mul R d
      (ring_matrix_mul R (ring_matrix_map (s:D->D) (e1m:D^2^2))
                         (ring_matrix_inv R m)) = e1m /\
    ring_matrix_mul R d
      (ring_matrix_mul R (ring_matrix_map (s:D->D) (e2m:D^2^2))
                         (ring_matrix_inv R m)) = e2m`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1m"; "e2m"] THEN CONJ_TAC THEN
    MATCH_MP_TAC ORBG_POINCARE_FIXED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R (ring_matrix_add R (e1m:D^2^2) e2m) /\
    ring_matrix R (ring_matrix_map (s:D->D) (e1m:D^2^2)) /\
    ring_matrix R (ring_matrix_map (s:D->D) (e2m:D^2^2)) /\
    ring_matrix R (ring_matrix_map (s:D->D) (ring_matrix_add R e1m e2m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R d
      (ring_matrix_mul R
         (ring_matrix_map (s:D->D) (ring_matrix_add R (e1m:D^2^2) e2m))
         (ring_matrix_inv R m)) = ring_matrix_add R e1m e2m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `R:D ring`; `s:D->D`; `e1m:D^2^2`;
                   `e2m:D^2^2`] RING_MATRIX_MAP_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_add R (e1m:D^2^2) e2m` THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [(* e m = d s(e) *)
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
                 RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID];
    ALL_TAC] THEN
  (* det e is a unit: its residue is not zero *)
  EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `pr:D->C`;
                 `ring_matrix_add R (e1m:D^2^2) e2m`]
    RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `pr:D->C`; `e1m:D^2^2`;
                 `e2m:D^2^2`] RING_MATRIX_MAP_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rand(concl th) = `e1m:D^2^2` || rand(concl th) = `e2m:D^2^2`) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "lambda"
     with Failure _ -> false)))) THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `pr:D->C`; `s:D->D`; `f:C->C`;
                 `n:num`; `pp1:num->D^2^2`; `a0:D`] ORBG_POINCARE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `pr:D->C`; `s:D->D`; `f:C->C`;
                 `n:num`; `pp2:num->D^2^2`; `b0:D`] ORBG_POINCARE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* GL2_INTEGRAL_TWISTED_CONJUGATE_CENTRALIZER: the setting                   *)
(* unramified_cyclic_dvr_extension of FLT/cbd_inert_defs.ml. If              *)
(* x^-1 d s(x) is integral for d = h'(d0) with N(d0) regular semisimple over *)
(* r', then x = t y with t d s(t)^-1 = d and y integral. Step 1: x^-1 N(d) x *)
(* is the image of N(m0), so x = t1 y1 with t1 in the centralizer of N(d)    *)
(* (plain lemma over r'). Step 2: m1 = y10 m0 s'(y10)^-1 has h'(m1) =        *)
(* t1^-1 d s(t1) and N(m1) = N(d0); so e0 m1 = d0 s'(e0) for some e0 in      *)
(* GL2(r') (GL2_TWISTED_CONJUGATE_SAME_NORM over the residue field of r',    *)
(* with LATTICE_INTEGRAL_RESIDUE_SETUP), and t = t1 h'(e0)^-1.               *)
(* ------------------------------------------------------------------------- *)

let GL2_INTEGRAL_TWISTED_CONJUGATE_CENTRALIZER = prove
 (`!(r:B ring) (kf:A ring) (h:B->A) (r':D ring) (kf':C ring) (h':D->C) (j:A->C)
   (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (d0:D^2^2) (x:C^2^2).
   unramified_cyclic_dvr_extension ((r,kf),h) ((r',kf'),h') (j,j') (s,s') p n
   /\ d0 IN group_carrier(general_linear_group r') /\ gl2_regular_semisimple r'
   (sigma_norm_pow (general_linear_group r') (ring_matrix_map s') n d0) /\ x IN
   group_carrier(general_linear_group kf') /\ group_mul (general_linear_group
   kf') (group_inv (general_linear_group kf') x) (group_mul
   (general_linear_group kf') (ring_matrix_map h' d0) (ring_matrix_map s x)) IN
   (IMAGE (ring_matrix_map h') (group_carrier(general_linear_group r'))) ==> ?t
   y. t IN {t | t IN group_carrier (general_linear_group kf':(C^2^2)group) /\
   group_mul (general_linear_group kf':(C^2^2)group) (group_mul
   (general_linear_group kf':(C^2^2)group) t (ring_matrix_map h' d0))
   (group_inv (general_linear_group kf':(C^2^2)group) ((ring_matrix_map s) t))
   = ring_matrix_map h' d0} /\ y IN (IMAGE (ring_matrix_map h')
   (group_carrier(general_linear_group r'))) /\ x = group_mul
   (general_linear_group kf') t y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[unramified_cyclic_dvr_extension; lattice_integral_aut;
              lattice_integral_hom; ring_automorphism; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(kf',kf') (s:C->C) /\
    ring_homomorphism(r',r') (s':D->D) /\
    ring_monomorphism(r',kf') (h':D->C) /\
    ring_homomorphism(r',kf') (h':D->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  (* the n-th iterate of s is the identity on kf' *)
  MP_TAC(ISPECL [`r':D ring`; `kf':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                 `n:num`] LATTICE_INTEGRAL_AUT_ITER_I) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[lattice_integral_aut; ring_automorphism]; DISCH_TAC] THEN
  ABBREV_TAC `gk = general_linear_group (kf':C ring):(C^2^2)group` THEN
  ABBREV_TAC `gr = general_linear_group (r':D ring):(D^2^2)group` THEN
  SUBGOAL_THEN
   `group_homomorphism ((gk:(C^2^2)group),gk) (ring_matrix_map (s:C->C)) /\
    group_homomorphism ((gr:(D^2^2)group),gr) (ring_matrix_map (s':D->D)) /\
    group_homomorphism (gr,gk) (ring_matrix_map (h':D->C))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gk"; "gr"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ASSUME t) THEN GEN_REWRITE_TAC LAND_CONV [group_homomorphism] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC)
   [`group_homomorphism ((gk:(C^2^2)group),gk) (ring_matrix_map (s:C->C))`;
    `group_homomorphism ((gr:(D^2^2)group),gr) (ring_matrix_map (s':D->D))`;
    `group_homomorphism ((gr:(D^2^2)group),(gk:(C^2^2)group)) (ring_matrix_map
      (h':D->C))`] THEN
  SUBGOAL_THEN
   `(!w:C^2^2. w IN group_carrier (gk:(C^2^2)group) ==> ring_matrix kf' w) /\
    (!w:D^2^2. w IN group_carrier (gr:(D^2^2)group) ==> ring_matrix r' w)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gk"; "gr"] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  (* s o h' = h' o s' on matrices *)
  SUBGOAL_THEN
   `!w:D^2^2. w IN group_carrier (gr:(D^2^2)group)
        ==> ring_matrix_map (h':D->C) (ring_matrix_map (s':D->D) w) =
            ring_matrix_map (s:C->C) (ring_matrix_map h' w)`
  (LABEL_TAC "hs") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_COMMUTE THEN
    EXISTS_TAC `r':D ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the integral conjugate *)
  FIRST_X_ASSUM(X_CHOOSE_THEN `m0:D^2^2` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_IMAGE]) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':D->C) (d0:D^2^2) IN group_carrier (gk:(C^2^2)group) /\
    ring_matrix_map (h':D->C) (m0:D^2^2) IN group_carrier gk /\
    ring_matrix_map (s:C->C) (x:C^2^2) IN group_carrier gk`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* norms: integral, compatible with h', and of twisted conjugates *)
  SUBGOAL_THEN
   `!w:D^2^2. w IN group_carrier (gr:(D^2^2)group)
        ==> sigma_norm_pow gr (ring_matrix_map (s':D->D)) n w IN
            group_carrier gr /\
            ring_matrix_map (h':D->C)
              (sigma_norm_pow gr (ring_matrix_map s') n w) =
            sigma_norm_pow (gk:(C^2^2)group) (ring_matrix_map (s:C->C)) n
              (ring_matrix_map h' w)`
  (LABEL_TAC "nm") THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["gk"; "gr"] THEN
    MATCH_MP_TAC SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP THEN
    ASM_REWRITE_TAC[lattice_integral_aut; ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:C^2^2) (b:C^2^2).
        a IN group_carrier (gk:(C^2^2)group) /\ b IN group_carrier gk
        ==> sigma_norm_pow gk (ring_matrix_map (s:C->C)) n
              (group_mul gk (group_inv gk a)
                 (group_mul gk b (ring_matrix_map s a))) =
            group_mul gk (group_inv gk a)
              (group_mul gk (sigma_norm_pow gk (ring_matrix_map s) n b) a)`
  (LABEL_TAC "nc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gk:(C^2^2)group`;
                   `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`;
                   `a:C^2^2`; `b:C^2^2`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_ITER_FIXED THEN
    EXISTS_TAC `kf':C ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cn = sigma_norm_pow (gr:(D^2^2)group) (ring_matrix_map (s':D->D)) n
     (d0:D^2^2)` THEN
  SUBGOAL_THEN
   `(cn:D^2^2) IN group_carrier (gr:(D^2^2)group) /\
    sigma_norm_pow (gk:(C^2^2)group) (ring_matrix_map (s:C->C)) n
      (ring_matrix_map h' d0) =
    ring_matrix_map (h':D->C) cn`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "nm" (MP_TAC o SPEC `d0:D^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `cn:D^2^2`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':D->C) (cn:D^2^2) IN group_carrier (gk:(C^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* Step 1: the conjugate of h'(N d0) by x is integral *)
  SUBGOAL_THEN
   `group_mul (gk:(C^2^2)group) (group_inv gk x)
      (group_mul gk (ring_matrix_map (h':D->C) (cn:D^2^2)) x) IN
    IMAGE (ring_matrix_map h') (group_carrier (gr:(D^2^2)group))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `sigma_norm_pow (gr:(D^2^2)group) (ring_matrix_map (s':D->D)) n
       (m0:D^2^2)` THEN
    USE_THEN "nm" (MP_TAC o SPEC `m0:D^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "nc" (MP_TAC o SPECL
     [`x:C^2^2`; `ring_matrix_map (h':D->C) (d0:D^2^2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r':D ring`; `kf':C ring`; `h':D->C`; `cn:D^2^2`;
                 `x:C^2^2`] GL2_INTEGRAL_CONJUGATE_CENTRALIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:C^2^2` (X_CHOOSE_THEN `y1:C^2^2`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cent"))
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y10:D^2^2` STRIP_ASSUME_TAC)
       (LABEL_TAC "xeq"))) o
   REWRITE_RULE
    [ASSUME `general_linear_group (kf':C ring):(C^2^2)group =
      (gk:(C^2^2)group)`;
     ASSUME `general_linear_group (r':D ring):(D^2^2)group =
       (gr:(D^2^2)group)`;
     group_centralizer; IN_ELIM_THM; IN_SING; IN_IMAGE])) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y1:C^2^2`)) THEN
  SUBGOAL_THEN
   `group_mul (gk:(C^2^2)group) t1 (ring_matrix_map (h':D->C) (cn:D^2^2)) =
    group_mul gk (ring_matrix_map h' cn) t1`
  ASSUME_TAC THENL
   [REMOVE_THEN "cent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':D->C) (y10:D^2^2) IN group_carrier (gk:(C^2^2)group) /\
    ring_matrix_map (s':D->D) (y10:D^2^2) IN group_carrier (gr:(D^2^2)group) /\
    ring_matrix_map (s:C->C) (t1:C^2^2) IN group_carrier gk /\
    ring_matrix_map (s:C->C) (ring_matrix_map (h':D->C) (y10:D^2^2)) IN
    group_carrier gk`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* Step 2: m1 = y10 m0 s'(y10)^-1 *)
  SUBGOAL_THEN
   `group_mul (gr:(D^2^2)group) (group_mul gr (y10:D^2^2) m0)
      (group_inv gr (ring_matrix_map (s':D->D) y10)) IN group_carrier gr`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ABBREV_TAC
   `m1 = group_mul (gr:(D^2^2)group) (group_mul gr (y10:D^2^2) m0)
           (group_inv gr (ring_matrix_map (s':D->D) y10))` THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':D->C) (m1:D^2^2) =
    group_mul (gk:(C^2^2)group) (group_inv gk t1)
      (group_mul gk (ring_matrix_map h' (d0:D^2^2))
                    (ring_matrix_map (s:C->C) t1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN
    SUBGOAL_THEN
     `ring_matrix_map (h':D->C)
        (group_mul (gr:(D^2^2)group) (group_mul gr (y10:D^2^2) m0)
           (group_inv gr (ring_matrix_map (s':D->D) y10))) =
      group_mul (gk:(C^2^2)group)
        (group_mul gk (ring_matrix_map h' y10) (ring_matrix_map h' m0))
        (group_inv gk (ring_matrix_map (s:C->C) (ring_matrix_map h' y10)))`
    SUBST1_TAC THENL
     [USE_THEN "hs" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th
         (ASSUME `(y10:D^2^2) IN group_carrier (gr:(D^2^2)group)`))]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_matrix_map (h':D->C) (m0:D^2^2)`)) THEN
    USE_THEN "xeq" SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C)
        (group_mul (gk:(C^2^2)group) t1 (ring_matrix_map (h':D->C)
          (y10:D^2^2))) =
      group_mul gk (ring_matrix_map s t1)
                   (ring_matrix_map s (ring_matrix_map h' y10))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (gr:(D^2^2)group) (ring_matrix_map (s':D->D)) n (m1:D^2^2)
     = cn`
  ASSUME_TAC THENL
   [USE_THEN "nm" (MP_TAC o SPEC `m1:D^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC(ISPECL [`r':D ring`; `kf':C ring`; `h':D->C`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
      `ring_matrix_map (h':D->C)
         (sigma_norm_pow (gr:(D^2^2)group) (ring_matrix_map (s':D->D)) n
           (m1:D^2^2))`)) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_matrix_map (h':D->C) (m1:D^2^2)`)) THEN
    USE_THEN "nc" (MP_TAC o SPECL
     [`t1:C^2^2`; `ring_matrix_map (h':D->C) (d0:D^2^2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_matrix_map (h':D->C) (cn:D^2^2)` &&
      not(is_var(lhs(concl th))))) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
      `group_mul (gk:(C^2^2)group) t1 (ring_matrix_map (h':D->C)
        (cn:D^2^2))`)) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  (* the residue field of r' and the twisted conjugacy of m1 and d0 *)
  MP_TAC(ISPECL [`r:B ring`; `r':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `eb:(B->bool)->(D->bool)`
     (X_CHOOSE_THEN `fq:(D->bool)->(D->bool)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r':D ring`; `(j':B->D) p`]
    PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN
    EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r':D ring`;
    `quotient_ring r' (ideal_generated r' {(j':B->D) p})`;
    `ring_coset r' (ideal_generated r' {(j':B->D) p})`;
    `s':D->D`; `fq:(D->bool)->(D->bool)`; `n:num`; `d0:D^2^2`; `m1:D^2^2`]
   GL2_TWISTED_CONJUGATE_SAME_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN
    EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:D^2^2` (STRIP_ASSUME_TAC o REWRITE_RULE
   [ASSUME `general_linear_group (r':D ring):(D^2^2)group =
     (gr:(D^2^2)group)`])) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':D->C) (e0:D^2^2) IN group_carrier (gk:(C^2^2)group) /\
    ring_matrix_map (s':D->D) (e0:D^2^2) IN group_carrier (gr:(D^2^2)group) /\
    ring_matrix_map (s:C->C) (ring_matrix_map (h':D->C) (e0:D^2^2)) IN
    group_carrier gk`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the equation over kf': e (t1^-1 d s(t1)) = d s(e) with e = h'(e0) *)
  SUBGOAL_THEN
   `group_mul (gk:(C^2^2)group) (ring_matrix_map (h':D->C) (e0:D^2^2))
      (group_mul gk (group_inv gk t1)
         (group_mul gk (ring_matrix_map h' (d0:D^2^2))
                       (ring_matrix_map (s:C->C) t1))) =
    group_mul gk (ring_matrix_map h' d0)
                 (ring_matrix_map s (ring_matrix_map h' e0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_matrix_map (h':D->C) (m1:D^2^2)`)) THEN
    USE_THEN "hs" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th
       (ASSUME `(e0:D^2^2) IN group_carrier (gr:(D^2^2)group)`))]) THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_map (h':D->C) (ring_matrix_mul r' (e0:D^2^2) (m1:D^2^2))`
       THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      SUBGOAL_THEN
       `ring_matrix_mul r' (e0:D^2^2) m1 = group_mul (gr:(D^2^2)group) e0 m1`
      SUBST1_TAC THENL
       [EXPAND_TAC "gr" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[]];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `ring_matrix_mul r' (e0:D^2^2) (m1:D^2^2)`)) THEN
      SUBGOAL_THEN
       `ring_matrix_mul r' (d0:D^2^2) (ring_matrix_map (s':D->D) e0) =
        group_mul (gr:(D^2^2)group) d0 (ring_matrix_map s' e0)`
      SUBST1_TAC THENL
       [EXPAND_TAC "gr" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (gk:(C^2^2)group) t1
       (group_inv gk (ring_matrix_map (h':D->C) (e0:D^2^2)))`;
    `group_mul (gk:(C^2^2)group) (ring_matrix_map (h':D->C) (e0:D^2^2))
                  (ring_matrix_map h' (y10:D^2^2))`] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C)
        (group_mul (gk:(C^2^2)group) t1
           (group_inv gk (ring_matrix_map (h':D->C) (e0:D^2^2)))) =
      group_mul gk (ring_matrix_map s t1)
        (group_inv gk (ring_matrix_map s (ring_matrix_map h' e0)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul (gk:(C^2^2)group)
        (group_mul gk t1
           (group_inv gk (ring_matrix_map (h':D->C) (e0:D^2^2))))
        (group_mul gk
           (group_mul gk (ring_matrix_map h' (d0:D^2^2))
              (ring_matrix_map (s:C->C) (ring_matrix_map h' e0)))
           (group_inv gk (ring_matrix_map s t1)))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `group_mul (gk:(C^2^2)group) (ring_matrix_map (h':D->C) (d0:D^2^2))
         (ring_matrix_map (s:C->C) (ring_matrix_map h' (e0:D^2^2)))`)) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul (gr:(D^2^2)group)
     (e0:D^2^2) y10` THEN
    ASM_SIMP_TAC[GROUP_MUL];
    USE_THEN "xeq" SUBST1_TAC THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Twisted norms and subgroups; multiplication by a central element.         *)
(* ------------------------------------------------------------------------- *)

let SIGMA_NORM_POW_IN_SUBGROUP = prove
 (`!(G:A group) (s:A->A) (U:A->bool) (n:num) (x:A).
        U subgroup_of G /\ (!y. y IN U ==> s y IN U) /\ x IN U
        ==> sigma_norm_pow G s n x IN U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow] THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[]]);;

let GROUP_CENTRALIZER_CENTRAL_MUL = prove
 (`!(G:A group) (z:A) (c:A).
        z IN group_carrier G /\ c IN group_carrier G /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z)
        ==> group_centralizer G {group_mul G z c} = group_centralizer G {c}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; group_centralizer; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MESON[]
   `(!y:A. P y /\ y = a ==> Q y) <=> (P a ==> Q a)`] THEN
  SUBGOAL_THEN `group_mul G z (c:A) IN group_carrier G`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_mul G z x = group_mul G x (z:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G x (group_mul G z c) = group_mul G z (group_mul G x (c:A))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `group_mul G (group_mul G x z) (c:A)` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G z c) x = group_mul G z (group_mul G c (x:A))`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MUL_LCANCEL THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_MUL) THEN ASM_REWRITE_TAC[]);;

let GROUP_TWISTED_CENTRALIZER_CENTRAL_LMUL = prove
 (`!(G:A group) (s:A->A) (z:A) (d:A).
        z IN group_carrier G /\ d IN group_carrier G /\
        (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z)
        ==> {t | t IN group_carrier G /\
                 group_mul G (group_mul G t (group_mul G z d))
                             (group_inv G (s t)) =
                 group_mul G z d} =
            {t | t IN group_carrier G /\
                 group_mul G (group_mul G t d) (group_inv G (s t)) = d}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A` THEN
  ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:A->A) t IN group_carrier G` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G z t = group_mul G t (z:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G t (group_mul G z d))
                (group_inv G ((s:A->A) t)) =
    group_mul G z (group_mul G (group_mul G t d) (group_inv G (s t)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G (group_mul G t z) d)
                  (group_inv G ((s:A->A) t))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN GROUP_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MUL_LCANCEL THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From conjugacy to twisted conjugacy. G a group with an endomorphism s     *)
(* of order dividing n, U a subgroup stable under s, d in U with twisted     *)
(* norm N(d) = d s(d) .. s^(n-1)(d). Suppose (plain) every w that conjugates *)
(* N(d) into U is a product of an element of the centralizer of N(d) and an  *)
(* element of U, and (lang) every m in U with N(m) = N(d) is e^-1 d s(e)     *)
(* with e in U. Then every x with x^-1 d s(x) in U is a product of an        *)
(* element t with t d s(t)^-1 = d and an element of U.                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CENTRALIZER_DECOMPOSITION = prove
 (`!(G:A group) (s:A->A) (n:num) (U:A->bool) (d:A) (x:A).
     group_homomorphism (G,G) s /\
     (!w. w IN group_carrier G ==> ITER n s w = w) /\
     U subgroup_of G /\ (!w. w IN U ==> s w IN U) /\
     d IN U /\ x IN group_carrier G /\
     group_mul G (group_inv G x) (group_mul G d (s x)) IN U /\
     (!w. w IN group_carrier G /\
          group_mul G (group_inv G w)
            (group_mul G (sigma_norm_pow G s n d) w) IN U
          ==> ?t y. t IN group_centralizer G {sigma_norm_pow G s n d} /\
                    y IN U /\ w = group_mul G t y) /\
     (!m. m IN U /\ sigma_norm_pow G s n m = sigma_norm_pow G s n d
          ==> ?e. e IN U /\ group_mul G e m = group_mul G d (s e))
     ==> ?t z. t IN {t | t IN group_carrier G /\
                         group_mul G (group_mul G t d) (group_inv G (s t)) =
                         d} /\
               z IN U /\ x = group_mul G t z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "it")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "su")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "plain")
       (LABEL_TAC "lang"))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC `cn = sigma_norm_pow G (s:A->A) n d` THEN
  SUBGOAL_THEN `(d:A) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(cn:A) IN U` ASSUME_TAC THENL
   [EXPAND_TAC "cn" THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cn:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the norm of a twisted conjugate *)
  SUBGOAL_THEN
   `!(a:A) (b:A). a IN group_carrier G /\ b IN group_carrier G
        ==> sigma_norm_pow G s n
              (group_mul G (group_inv G a) (group_mul G b ((s:A->A) a))) =
            group_mul G (group_inv G a)
              (group_mul G (sigma_norm_pow G s n b) a)`
  (LABEL_TAC "nc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `a:A`; `b:A`]
      SIGMA_NORM_POW_SIGMA_CONJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "it" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* x conjugates the norm of d into U *)
  SUBGOAL_THEN
   `group_mul G (group_inv G x) (group_mul G cn x) IN (U:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "nc" (MP_TAC o SPECL [`x:A`; `d:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `cn:A`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SIGMA_NORM_POW_IN_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "plain" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `y1:A`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cent"))
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `group_mul G t1 cn = group_mul G cn (t1:A)` ASSUME_TAC THENL
   [REMOVE_THEN "cent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y1:A) IN group_carrier G /\ (s:A->A) y1 IN U /\
    s y1 IN group_carrier G /\ s t1 IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) (group_mul G t1 y1) = group_mul G (s t1) (s y1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* m1 = y1 (x^-1 d s(x)) s(y1)^-1 = t1^-1 d s(t1) is in U *)
  SUBGOAL_THEN
   `group_mul G (group_inv G t1) (group_mul G d ((s:A->A) t1)) IN
    group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G t1) (group_mul G d ((s:A->A) t1)) IN U`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G (group_inv G t1) (group_mul G d ((s:A->A) t1)) =
      group_mul G
        (group_mul G y1
          (group_mul G (group_inv G (group_mul G t1 y1))
             (group_mul G d (s (group_mul G t1 y1)))))
        (group_inv G (s y1))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `(s:A->A) (group_mul G t1 y1)`)) THEN
      GROUP_TAC;
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBGROUP_INV THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC
   `m1 = group_mul G (group_inv G t1) (group_mul G d ((s:A->A) t1))` THEN
  SUBGOAL_THEN `sigma_norm_pow G (s:A->A) n m1 = cn` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN
    USE_THEN "nc" (MP_TAC o SPECL [`t1:A`; `d:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `cn:A` &&
      not(is_var(lhs(concl th))))) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `group_mul G t1 (cn:A)`)) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  USE_THEN "lang" (MP_TAC o SPEC `m1:A`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:A) IN group_carrier G /\ (s:A->A) e IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul G t1 (group_inv G e):A`; `group_mul G e y1:A`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    SUBGOAL_THEN
     `(s:A->A) (group_mul G t1 (group_inv G e)) =
      group_mul G (s t1) (group_inv G (s e))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G t1 (group_inv G e))
        (group_mul G (group_mul G d ((s:A->A) e)) (group_inv G (s t1)))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `group_mul G d ((s:A->A) e)`)) THEN
    EXPAND_TAC "m1" THEN GROUP_TAC;
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Units and scalar matrices under a monomorphism of rings.                  *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_SUBRING_GENERATED_MONOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) (f:A->B) y.
        ring_monomorphism(r,r') f /\
        ring_unit (subring_generated r' (IMAGE f (ring_carrier r))) y
        ==> ?a. ring_unit r a /\ f a = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `r:A ring`; `r':B ring`]
    RING_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[ring_image] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_epimorphism] o
    MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(REWRITE_RULE[GSYM th2] th1))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THEN EXISTS_TAC `a:A` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subring_generated r' (IMAGE (f:A->B) (ring_carrier r))`;
    `f:A->B`; `a:A`] RING_UNIT_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_REWRITE_TAC[]);;

let RING_MATRIX_SCALAR_IN_GL_IMAGE = prove
 (`!(r:A ring) (r':B ring) (f:A->B) c.
        ring_monomorphism(r,r') f
        ==> (ring_matrix_scalar r' c:B^N^N IN
             IMAGE (ring_matrix_map f)
                   (group_carrier(general_linear_group r)) <=>
             ?a. ring_unit r a /\ f a = c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:A^N^N` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_matrix r (g0:A^N^N)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g0:A^N^N)$1$1 IN ring_carrier r` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_matrix]) THEN
      REWRITE_TAC[DIMINDEX_GE_1; LE_REFL];
      ALL_TAC] THEN
    EXISTS_TAC `(g0:A^N^N)$1$1` THEN
    SUBGOAL_THEN `(f:A->B) ((g0:A^N^N)$1$1) = c` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:B^N^N. m$1$1` o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `ring_matrix_scalar r' (c:B):B^N^N`)) THEN
      REWRITE_TAC[] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
               DIMINDEX_GE_1; LE_REFL] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_scalar r ((g0:A^N^N)$1$1):A^N^N = g0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `r':B ring`; `f:A->B`] THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
                   (ASSUME `ring_homomorphism(r,r') (f:A->B)`)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(g0:A^N^N) IN group_carrier(general_linear_group r)` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_scalar r (a:A):A^N^N` THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism applied to a sum of products with a "delta" factor.   *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUM_MUL_DELTA = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (n:num) (u:num->A) (w:num->A) j.
        ring_homomorphism(r,r') f /\ j < n /\
        (!i. u i IN ring_carrier r) /\ (!i. w i IN ring_carrier r) /\
        (!i. i < n ==> f(w i) = if i = j then ring_1 r' else ring_0 r')
        ==> f(ring_sum r {i | i < n} (\i. ring_mul r (u i) (w i))) = f(u j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. (f:A->B) ((u:num->A) i) IN ring_carrier r'`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               RING_MUL; FINITE_NUMSEG_LT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r' {i:num | i < n}
      (\i. if i = j then (f:A->B) (u j) else ring_0 r')` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(r,r') (f:A->B)`)] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General linear groups of product rings: equality and decompositions by    *)
(* components.                                                               *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_PRODUCT_RING_EQ = prove
 (`!(ks:K->bool) (r:K->A ring) (w:(K->A)^N^M) (w':(K->A)^N^M).
        ring_matrix (product_ring ks r) w /\
        ring_matrix (product_ring ks r) w' /\
        (!i. i IN ks
             ==> ring_matrix_map (\z:K->A. z i) w =
                 ring_matrix_map (\z:K->A. z i) w')
        ==> w = w'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; PRODUCT_RING] THEN
  STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`ks:K->bool`; `\i:K. ring_carrier((r:K->A ring) i)`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:A^N^M. m$a$b` o
    C MATCH_MP (ASSUME `(i:K) IN ks`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let GENERAL_LINEAR_GROUP_PRODUCT_RING_EQ = prove
 (`!(ks:K->bool) (r:K->A ring) (w:(K->A)^N^N) (w':(K->A)^N^N).
        w IN group_carrier(general_linear_group(product_ring ks r)) /\
        w' IN group_carrier(general_linear_group(product_ring ks r)) /\
        (!i. i IN ks
             ==> ring_matrix_map (\z:K->A. z i) w =
                 ring_matrix_map (\z:K->A. z i) w')
        ==> w = w'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_PRODUCT_RING_EQ THEN
  MAP_EVERY EXISTS_TAC [`ks:K->bool`; `r:K->A ring`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[]);;

let GENERAL_LINEAR_GROUP_PRODUCT_RING_PROJECTION = prove
 (`!(ks:K->bool) (r:K->A ring) i.
        i IN ks
        ==> (!w:(K->A)^N^N.
                w IN group_carrier(general_linear_group(product_ring ks r))
                ==> ring_matrix_map (\z:K->A. z i) w IN
                    group_carrier(general_linear_group (r i))) /\
            (!(w:(K->A)^N^N) w'.
                w IN group_carrier(general_linear_group(product_ring ks r)) /\
                w' IN group_carrier(general_linear_group(product_ring ks r))
                ==> ring_matrix_map (\z:K->A. z i)
                      (group_mul (general_linear_group(product_ring ks r))
                                 w w') =
                    group_mul (general_linear_group (r i))
                      (ring_matrix_map (\z:K->A. z i) w)
                      (ring_matrix_map (\z:K->A. z i) w')) /\
            (!w:(K->A)^N^N.
                w IN group_carrier(general_linear_group(product_ring ks r))
                ==> ring_matrix_map (\z:K->A. z i)
                      (group_inv (general_linear_group(product_ring ks r)) w) =
                    group_inv (general_linear_group (r i))
                      (ring_matrix_map (\z:K->A. z i) w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`product_ring ks (r:K->A ring)`; `(r:K->A ring) i`;
                 `\z:K->A. z i`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_PRODUCT_PROJECTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* If x is, at every component, a product of an element of the centralizer   *)
(* of the component of cn and an element of U i, then x = t y with t in the  *)
(* centralizer of cn and y with components in the U i.                       *)

let GENERAL_LINEAR_GROUP_PRODUCT_RING_CENTRALIZER_DECOMPOSITION = prove
 (`!(ks:K->bool) (r:K->A ring) (U:K->A^N^N->bool)
    (cn:(K->A)^N^N) (x:(K->A)^N^N).
     cn IN group_carrier(general_linear_group(product_ring ks r)) /\
     x IN group_carrier(general_linear_group(product_ring ks r)) /\
     (!i. i IN ks
          ==> ?t y. t IN group_centralizer (general_linear_group (r i))
                           {ring_matrix_map (\z:K->A. z i) cn} /\
                    y IN U i /\
                    y IN group_carrier(general_linear_group (r i)) /\
                    ring_matrix_map (\z:K->A. z i) x =
                    group_mul (general_linear_group (r i)) t y)
     ==> ?t y. t IN group_centralizer
                      (general_linear_group(product_ring ks r)) {cn} /\
               y IN group_carrier(general_linear_group(product_ring ks r)) /\
               (!i. i IN ks ==> ring_matrix_map (\z:K->A. z i) y IN U i) /\
               x = group_mul (general_linear_group(product_ring ks r)) t y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `tq:K->A^N^N` (X_CHOOSE_THEN `yq:K->A^N^N`
   (LABEL_TAC "loc"))) THEN
  ABBREV_TAC
   `tg:(K->A)^N^N =
    lambda a b. RESTRICTION ks (\j. ((tq:K->A^N^N) j)$a$b)` THEN
  ABBREV_TAC
   `yg:(K->A)^N^N =
    lambda a b. RESTRICTION ks (\j. ((yq:K->A^N^N) j)$a$b)` THEN
  SUBGOAL_THEN
   `(tg:(K->A)^N^N) IN
    group_carrier(general_linear_group(product_ring ks r)) /\
    (yg:(K->A)^N^N) IN
    group_carrier(general_linear_group(product_ring ks r))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tg"; "yg"] THEN CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_PRODUCT_RING_GLUE THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ks
        ==> ring_matrix_map (\z:K->A. z i) (tg:(K->A)^N^N) =
            (tq:K->A^N^N) i /\
            ring_matrix_map (\z:K->A. z i) (yg:(K->A)^N^N) =
            (yq:K->A^N^N) i`
  (LABEL_TAC "comp") THENL
   [MAP_EVERY EXPAND_TAC ["tg"; "yg"] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_PROJECTION_GLUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`tg:(K->A)^N^N`; `yg:(K->A)^N^N`] THEN
  ASM_REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:(K->A)^N^N` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_PRODUCT_RING_EQ THEN
    MAP_EVERY EXISTS_TAC [`ks:K->bool`; `r:K->A ring`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ks:K->bool`; `r:K->A ring`; `i:K`]
      GENERAL_LINEAR_GROUP_PRODUCT_RING_PROJECTION) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_PRODUCT_RING_EQ THEN
    MAP_EVERY EXISTS_TAC [`ks:K->bool`; `r:K->A ring`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ks:K->bool`; `r:K->A ring`; `i:K`]
      GENERAL_LINEAR_GROUP_PRODUCT_RING_PROJECTION) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Images under the iterates of a function.                                  *)
(* ------------------------------------------------------------------------- *)

let IMAGE_ITER_CLAUSES = prove
 (`(!(f:A->A) s. IMAGE (ITER 0 f) s = s) /\
   (!(f:A->A) c s. IMAGE (ITER (SUC c) f) s = IMAGE f (IMAGE (ITER c f) s))`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; ITER] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Twisted conjugacy in a product of rings whose components are permuted in  *)
(* one cycle. Let rr = product_ring ks r, s an endomorphism of rr of order   *)
(* dividing n, eps an element whose iterates under s are, at every component *)
(* i, the unit vectors of one index j < n (so eps is the idempotent of one   *)
(* component and s permutes the components cyclically), and U a subgroup of  *)
(* GL2(rr), stable under s, that is defined by conditions on the components. *)
(* If d, m in U have the same twisted norm then e m = d s(e) for some e in   *)
(* U: the Poincare series e = sum_i P_i s^i(eps), P_i = N_i(d) N_i(m)^-1,    *)
(* has at every component the component of one P_j (no residue field and no  *)
(* condition on the norm is needed here).                                    *)
(* ------------------------------------------------------------------------- *)

let GL2_PRODUCT_RING_TWISTED_CONJUGATE_SAME_NORM = prove
 (`!(ks:K->bool) (r:K->A ring) (s:(K->A)->(K->A)) (n:num)
    (U:(K->A)^2^2->bool) (eps:K->A) (d:(K->A)^2^2) (m:(K->A)^2^2).
     ring_homomorphism(product_ring ks r,product_ring ks r) s /\
     (!x. x IN ring_carrier(product_ring ks r) ==> ITER n s x = x) /\
     U subgroup_of general_linear_group(product_ring ks r) /\
     (!w. w IN U ==> ring_matrix_map s w IN U) /\
     (!e. e IN group_carrier(general_linear_group(product_ring ks r)) /\
          (!i. i IN ks
               ==> ?w. w IN U /\
                       ring_matrix_map (\z:K->A. z i) e =
                       ring_matrix_map (\z:K->A. z i) w)
          ==> e IN U) /\
     eps IN ring_carrier(product_ring ks r) /\
     (!i. i IN ks
          ==> ?j. j < n /\
                  !c. c < n
                      ==> ITER c s eps i =
                          if c = j then ring_1 (r i) else ring_0 (r i)) /\
     d IN U /\ m IN U /\
     sigma_norm_pow (general_linear_group(product_ring ks r))
       (ring_matrix_map s) n m =
     sigma_norm_pow (general_linear_group(product_ring ks r))
       (ring_matrix_map s) n d
     ==> ?e. e IN U /\
             group_mul (general_linear_group(product_ring ks r)) e m =
             group_mul (general_linear_group(product_ring ks r)) d
               (ring_matrix_map s e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "it")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "su")
    (CONJUNCTS_THEN2 (LABEL_TAC "loc") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "idem") STRIP_ASSUME_TAC))))))) THEN
  ABBREV_TAC `rr = product_ring ks (r:K->A ring)` THEN
  ABBREV_TAC
   `G = general_linear_group (rr:(K->A)ring):((K->A)^2^2)group` THEN
  MP_TAC(ISPECL [`rr:(K->A)ring`; `rr:(K->A)ring`; `s:(K->A)->(K->A)`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  (* the partial norms of d and m and the family P *)
  ABBREV_TAC
   `pd = \i. sigma_norm_pow G (ring_matrix_map (s:(K->A)->(K->A))) i
               (d:(K->A)^2^2)` THEN
  ABBREV_TAC
   `pm = \i. sigma_norm_pow G (ring_matrix_map (s:(K->A)->(K->A))) i
               (m:(K->A)^2^2)` THEN
  SUBGOAL_THEN
   `(!i. (pd:num->(K->A)^2^2) i IN U) /\ (!i. (pm:num->(K->A)^2^2) i IN U)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pd"; "pm"] THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. (pd:num->(K->A)^2^2) i IN group_carrier G) /\
    (!i. (pm:num->(K->A)^2^2) i IN group_carrier G) /\
    (d:(K->A)^2^2) IN group_carrier G /\ (m:(K->A)^2^2) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(pd:num->(K->A)^2^2) 0 = group_id G /\
    (pm:num->(K->A)^2^2) 0 = group_id G /\
    (!i. pd(SUC i) =
         group_mul G d (ring_matrix_map (s:(K->A)->(K->A)) (pd i))) /\
    (!i. pm(SUC i) = group_mul G m (ring_matrix_map s (pm i))) /\
    pm n = pd n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pd"; "pm"] THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[sigma_norm_pow];
    ALL_TAC] THEN
  ABBREV_TAC
   `pp1 = \i. group_mul G ((pd:num->(K->A)^2^2) i)
                (group_inv G ((pm:num->(K->A)^2^2) i))` THEN
  SUBGOAL_THEN `!i. (pp1:num->(K->A)^2^2) i IN U` ASSUME_TAC THENL
   [EXPAND_TAC "pp1" THEN REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (pp1:num->(K->A)^2^2) i IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(pp1:num->(K->A)^2^2) n = pp1 0 /\
    (!i. pp1(SUC i) =
         group_mul G d
          (group_mul G (ring_matrix_map (s:(K->A)->(K->A)) (pp1 i))
                       (group_inv G m)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pp1" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
      X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN
       `ring_matrix_map (s:(K->A)->(K->A))
          (group_mul G ((pd:num->(K->A)^2^2) i)
                       (group_inv G ((pm:num->(K->A)^2^2) i))) =
        group_mul G (ring_matrix_map s (pd i))
                    (group_inv G (ring_matrix_map s (pm i)))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (s:(K->A)->(K->A)) ((pd:num->(K->A)^2^2) i) IN
        group_carrier G /\
        ring_matrix_map (s:(K->A)->(K->A)) ((pm:num->(K->A)^2^2) i) IN
        group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      GROUP_TAC];
    ALL_TAC] THEN
  (* matrices over rr and the Poincare series *)
  SUBGOAL_THEN `!w:(K->A)^2^2. w IN group_carrier G ==> ring_matrix rr w`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix rr (d:(K->A)^2^2) /\
    (!i. ring_matrix rr ((pp1:num->(K->A)^2^2) i))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `em:(K->A)^2^2 = lambda j k. ring_sum rr {i | i < n}
      (\i. ring_mul rr (((pp1:num->(K->A)^2^2) i)$j$k)
                       (ITER i (s:(K->A)->(K->A)) eps))` THEN
  SUBGOAL_THEN `ring_matrix rr (em:(K->A)^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "em" THEN REWRITE_TAC[ring_matrix] THEN
    SIMP_TAC[LAMBDA_BETA; RING_SUM];
    ALL_TAC] THEN
  (* at the component i the series is the component of one P j *)
  SUBGOAL_THEN
   `!i. i IN ks
        ==> ?j. j < n /\
                ring_matrix_map (\z:K->A. z i) (em:(K->A)^2^2) =
                ring_matrix_map (\z:K->A. z i) ((pp1:num->(K->A)^2^2) j)`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "idem" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dl")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "em" THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rr:(K->A)ring`; `(r:K->A ring) i`; `\z:K->A. z i`; `n:num`;
      `\c:num. ((pp1:num->(K->A)^2^2) c)$a$b`;
      `\c:num. ITER c (s:(K->A)->(K->A)) eps`; `j:num`]
      RING_HOMOMORPHISM_SUM_MUL_DELTA) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "rr" THEN MATCH_MP_TAC RING_HOMOMORPHISM_PRODUCT_PROJECTION
      THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:num` THEN
      MP_TAC(SPEC `c:num`
       (ASSUME `!i. ring_matrix rr ((pp1:num->(K->A)^2^2) i)`)) THEN
      REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:num` THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rr:(K->A)ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ITER];
      USE_THEN "dl" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(em:(K->A)^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "rr"] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT2)) THEN
    MP_TAC(ISPECL [`ks:K->bool`; `r:K->A ring`; `i:K`]
      (INST_TYPE [`:2`,`:N`]
        GENERAL_LINEAR_GROUP_PRODUCT_RING_PROJECTION)) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(em:(K->A)^2^2) IN U` ASSUME_TAC THENL
   [USE_THEN "loc" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(pp1:num->(K->A)^2^2) j` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the series is fixed by e |-> d s(e) m^-1 *)
  SUBGOAL_THEN
   `group_mul G d
      (group_mul G (ring_matrix_map (s:(K->A)->(K->A)) (em:(K->A)^2^2))
                   (group_inv G m)) = em`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G =
      ring_matrix_mul (rr:(K->A)ring)
        :(K->A)^2^2->(K->A)^2^2->(K->A)^2^2 /\
      group_inv G =
      ring_matrix_inv (rr:(K->A)ring):(K->A)^2^2->(K->A)^2^2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "em" THEN
    MATCH_MP_TAC ORBG_POINCARE_FIXED THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:(K->A)->(K->A)) (em:(K->A)^2^2) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `em:(K->A)^2^2` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (em:(K->A)^2^2) m =
    group_mul G
      (group_mul G d
         (group_mul G (ring_matrix_map (s:(K->A)->(K->A)) em)
                      (group_inv G m))) m`
  SUBST1_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM ACCEPT_TAC;
    GROUP_TAC]);;

(* ========================================================================= *)
(* PART 2. THE GOOD PRIMES.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ORB_GOOD_LOCAL: the plain lemma at the completion of the integers of      *)
(* k at v (local_integral_set k v is the image of GL2 of the completed       *)
(* integers, LOCAL_INTEGRAL_SET_EQ_IMAGE).                                   *)
(* ------------------------------------------------------------------------- *)

let ORB_GOOD_LOCAL = prove
 (`!(k:A ring) (v:A->bool) (c:((num->A->bool)#(num->A->bool)->bool)^2^2)
   (x:((num->A->bool)#(num->A->bool)->bool)^2^2). number_field k /\ prime_ideal
   (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\ c IN local_integral_set k v
   /\ ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers
   k) v)) (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) v))
   (ring_matrix_trace (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) (c)) 2) (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
   k) v)) (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) 4) (ring_matrix_det (fraction_ring(adic_completion_ring
   (ring_of_integers k) v)) (c)))) IN local_integral_set k v /\ x IN
   group_carrier (general_linear_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
   /\ group_mul (general_linear_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
   (group_inv (general_linear_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
   x) (group_mul (general_linear_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) c
   x) IN local_integral_set k v ==> ?t y. t IN group_centralizer
   (general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
   k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) {c} /\ y IN
   local_integral_set k v /\ x = group_mul
   (general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
   k) v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) t y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; STRIP_TAC] THEN
  ABBREV_TAC `rv = adic_completion_ring (ring_of_integers (k:A ring)) v` THEN
  ABBREV_TAC
   `hv = ring_fractionate (rv:(num->A->bool)ring) {a | ring_regular rv a}`
  THEN
  SUBGOAL_THEN
   `field_of_fractions (rv,fraction_ring rv)
      (hv:(num->A->bool)->((num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "hv" THEN REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c0:(num->A->bool)^2^2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
    GEN_REWRITE_RULE I [IN_IMAGE] o check (fun th ->
      lhand(concl th) =
      `c:((num->A->bool)#(num->A->bool)->bool)^2^2`)) THEN
  MATCH_MP_TAC GL2_INTEGRAL_CONJUGATE_CENTRALIZER THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`rv:(num->A->bool)ring`; `fraction_ring (rv:(num->A->bool)ring)`;
    `hv:(num->A->bool)->((num->A->bool)#(num->A->bool)->bool)`]
   GL2_REGULAR_SEMISIMPLE_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The primes above v: integral units stay integral units in the completions *)
(* above (by the valuations).                                                *)
(* ------------------------------------------------------------------------- *)

let ORBG_FIBRE_HOM_INTEGRAL_UNIT_SCALAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool) u.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v /\
     ring_matrix_scalar
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)) u IN
     local_integral_set k v
     ==> ring_matrix_scalar
           (fraction_ring(adic_completion_ring (ring_of_integers l) q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h v q u) IN
         local_integral_set l q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `q:B->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; STRIP_TAC] THEN
  ABBREV_TAC `ov = adic_completion_ring (ring_of_integers (k:A ring)) v` THEN
  ABBREV_TAC
   `frv = ring_fractionate (ov:(num->A->bool)ring) {a | ring_regular ov a}`
  THEN
  ABBREV_TAC `oq = adic_completion_ring (ring_of_integers (l:B ring)) q` THEN
  ABBREV_TAC
   `frq = ring_fractionate (oq:(num->B->bool)ring) {a | ring_regular oq a}`
  THEN
  SUBGOAL_THEN
   `ring_monomorphism (ov,fraction_ring ov)
      (frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
    ring_monomorphism (oq,fraction_ring oq)
      (frq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["frv"; "frq"] THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP RING_MATRIX_SCALAR_IN_GL_IMAGE (ASSUME
     `ring_monomorphism (ov,fraction_ring ov)
       (frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`)]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_SCALAR_IN_GL_IMAGE (ASSUME
     `ring_monomorphism (oq,fraction_ring oq)
       (frq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool)`)] THEN
  MATCH_MP_TAC RING_UNIT_SUBRING_GENERATED_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `fraction_ring (oq:(num->B->bool)ring)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_homomorphism (ov,fraction_ring ov)
      (frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a IN
    ring_carrier (fraction_ring ov)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ov:(num->A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit
     (subring_generated (fraction_ring ov)
       (IMAGE (frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
              (ring_carrier ov))) (frv a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ov:(num->A->bool)ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  (* its valuation is 0, hence that of its image; the image is a unit *)
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `v:A->bool`;
    `(frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a`]
   FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`;
    `(frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a`]
   PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; INT_MUL_RZERO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (fraction_ring (oq:(num->B->bool)ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `oq:(num->B->bool)ring`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    SUBGOAL_THEN `integral_domain (oq:(num->B->bool)ring)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `q:B->bool`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v q
      ((frv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a)`]
   FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[FIELD_UNIT]);;

(* The image in the fibre ring of an integral unit scalar of K_v is an       *)
(* integral unit scalar (componentwise, SEMILOCAL_INTEGRAL_SET_PRODUCT).     *)

let ORBG_SCALAR_FIBRE_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) u.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ring_matrix_scalar
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)) u IN
     local_integral_set k v
     ==> ring_matrix_scalar (completion_fibre (k,l) h v)
           (completion_fibre_hom (k,l) h v u) IN
         semilocal_integral_set (k,l) h v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
    THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [local_integral_set])
    THEN
    REWRITE_TAC[integral_units_set; IN_ELIM_THM;
                IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) P)`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B) v`; `q:B->bool`]
   RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [prime_fibre]) THEN
  ASM_REWRITE_TAC[completion_fibre_hom; RESTRICTION] THEN
  MATCH_MP_TAC ORBG_FIBRE_HOM_INTEGRAL_UNIT_SCALAR THEN
  ASM_REWRITE_TAC[prime_fibre]);;

(* If the image of c in the fibre ring is conjugate to cn and the            *)
(* discriminant of c is an integral unit, then the discriminant of cn is an  *)
(* integral unit of the fibre ring (as scalar matrices).                     *)

let ORBG_NORM_DISCRIMINANT_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (c:((num->A->bool)#(num->A->bool)->bool)^2^2)
    (cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     c IN local_integral_set k v /\
     ring_matrix_scalar
       (fraction_ring(adic_completion_ring (ring_of_integers k) v))
       (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
         (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (ring_matrix_trace
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)) c)
           2)
         (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (ring_of_num
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)) 4)
           (ring_matrix_det
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             c))) IN
     local_integral_set k v /\
     cn IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     y IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     ring_matrix_map (completion_fibre_hom (k,l) h v) c =
     group_mul (general_linear_group(completion_fibre (k,l) h v))
       (group_inv (general_linear_group(completion_fibre (k,l) h v)) y)
       (group_mul (general_linear_group(completion_fibre (k,l) h v)) cn y)
     ==> ring_matrix_scalar (completion_fibre (k,l) h v)
           (ring_sub (completion_fibre (k,l) h v)
             (ring_pow (completion_fibre (k,l) h v)
               (ring_matrix_trace (completion_fibre (k,l) h v) cn) 2)
             (ring_mul (completion_fibre (k,l) h v)
               (ring_of_num (completion_fibre (k,l) h v) 4)
               (ring_matrix_det (completion_fibre (k,l) h v) cn))) IN
         semilocal_integral_set (k,l) h v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_CONJUGATE_TRACE_DET)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   GL2_DISCRIMINANT_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [local_integral_set] o
      check (fun th -> is_var(lhand(concl th)))) THEN
    REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ORBG_SCALAR_FIBRE_INTEGRAL THEN ASM_REWRITE_TAC[]);;

(* A generator of the Galois group of an extension of prime degree is not    *)
(* the identity.                                                             *)

let ORBG_GENERATOR_NOT_ID = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h
     ==> ~(sg = group_id(galois_group(k,l) h))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) (h:A->B)`;
    `{group_id (galois_group (k:A ring,l:B ring) (h:A->B))}`]
   TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN
  ASM_MESON_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* One prime w above v: the setting of GL2_INTEGRAL_TWISTED_CONJUGATE_       *)
(* CENTRALIZER, by INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION.              *)
(* ------------------------------------------------------------------------- *)

let ORBG_TWISTED_LOCAL_INERT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool)
    (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
     d IN semilocal_integral_set (k,l) h v /\
     ring_matrix_scalar (completion_fibre (k,l) h v)
       (ring_sub (completion_fibre (k,l) h v)
         (ring_pow (completion_fibre (k,l) h v)
           (ring_matrix_trace (completion_fibre (k,l) h v)
             (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h v))
                (ring_matrix_map (sigma_tensor (k,l) h v sg))
                (extension_degree(k,l) h) d)) 2)
         (ring_mul (completion_fibre (k,l) h v)
           (ring_of_num (completion_fibre (k,l) h v) 4)
           (ring_matrix_det (completion_fibre (k,l) h v)
             (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h v))
                (ring_matrix_map (sigma_tensor (k,l) h v sg))
                (extension_degree(k,l) h) d)))) IN
     semilocal_integral_set (k,l) h v /\
     x IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     group_mul (general_linear_group(completion_fibre (k,l) h v))
       (group_inv (general_linear_group(completion_fibre (k,l) h v)) x)
       (group_mul (general_linear_group(completion_fibre (k,l) h v)) d
          (sigma_gl (k,l) h v sg x)) IN
     semilocal_integral_set (k,l) h v
     ==> ?t z. t IN {t | t IN group_carrier
                          (general_linear_group(completion_fibre (k,l) h v)) /\
                         group_mul (general_linear_group
                                     (completion_fibre (k,l) h v))
                           (group_mul (general_linear_group
                                        (completion_fibre (k,l) h v)) t d)
                           (group_inv (general_linear_group
                                        (completion_fibre (k,l) h v))
                              (sigma_gl (k,l) h v sg t)) = d} /\
               z IN semilocal_integral_set (k,l) h v /\
               x = group_mul (general_linear_group(completion_fibre (k,l) h v))
                     t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBG_GENERATOR_NOT_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `pv:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
    `pv:num->A->bool`] INERT_PLACE_UNRAMIFIED_CYCLIC_DVR_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `h':(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`
   (X_CHOOSE_THEN `j':(num->A->bool)->(num->B->bool)`
     (X_CHOOSE_THEN `s':(num->B->bool)->(num->B->bool)`
       STRIP_ASSUME_TAC))) THEN
  (* the integral set is the image of GL2 of the integers at w; d = h'(d0) *)
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) =
    `semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sigma_gl]) THEN REWRITE_TAC[sigma_gl] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d0:(num->B->bool)^2^2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
    GEN_REWRITE_RULE I [IN_IMAGE] o check (fun th ->
      is_var(lhand(concl th)) && fst(dest_var(lhand(concl th))) = "d")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unramified_cyclic_dvr_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o check (fun th ->
      rand(concl th) =
      `h':(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`))
  THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (l:B ring)) w`;
    `completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `h':(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
    `sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg`;
    `s':(num->B->bool)->(num->B->bool)`;
    `extension_degree (k:A ring,l:B ring) (h:A->B)`;
    `d0:(num->B->bool)^2^2`]
   (INST_TYPE [`:2`,`:N`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) v`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}`;
    `adic_completion_ring (ring_of_integers (l:B ring)) w`;
    `completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `h':(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
    `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) v`;
    `j':(num->A->bool)->(num->B->bool)`;
    `sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg`;
    `s':(num->B->bool)->(num->B->bool)`;
    `pv:num->A->bool`;
    `extension_degree (k:A ring,l:B ring) (h:A->B)`;
    `d0:(num->B->bool)^2^2`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   GL2_INTEGRAL_TWISTED_CONJUGATE_CENTRALIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (l:B ring)) w`;
      `completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
      `h':(num->B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
     GL2_REGULAR_SEMISIMPLE_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Several primes above v: the Galois group permutes them in one cycle       *)
(* (PRIME_FIBRE_GALOIS_CYCLE), and sigma_tensor moves the idempotent of one  *)
(* prime to the idempotent of its image.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBG_ITER_IMAGE_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ w0 IN prime_fibre (k,l) h v
     ==> !c. IMAGE (ITER c sg) w0 IN prime_fibre (k,l) h v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[IMAGE_ITER_CLAUSES] THEN
  MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[]);;

(* IMAGE sg is injective on the primes above v *)

let ORBG_FIBRE_SG_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) p1 p2.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     p1 IN prime_fibre (k,l) h v /\ p2 IN prime_fibre (k,l) h v /\
     IMAGE sg p1 = IMAGE sg p2
     ==> p1 = p2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`;
                 `sg:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `p1:B->bool` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `p2:B->bool` (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `p1:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `p2:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN MESON_TAC[]);;

(* the component of sigma_tensor at the image of a prime of the fibre *)

let ORBG_SIGMA_TENSOR_AT_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (q:B->bool) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v
     ==> sigma_tensor (k,l) h v sg x (IMAGE sg q) =
         adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
           sg q (IMAGE sg q) (x q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (sg:B->B) q IN prime_fibre (k:A ring,l:B ring) (h:A->B) v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sigma_tensor; RESTRICTION] THEN
  MATCH_MP_TAC FINITE_ADELE_GALOIS_COMPONENT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* the iterates of sigma_tensor on the idempotent of the prime w0 *)

let ORBG_SIGMA_TENSOR_INDICATOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     w0 IN prime_fibre (k,l) h v
     ==> !c q. q IN prime_fibre (k,l) h v
               ==> ITER c (sigma_tensor (k,l) h v sg)
                     (RESTRICTION (prime_fibre (k,l) h v)
                        (\p. if p = w0
                             then ring_1 (fraction_ring(adic_completion_ring
                                            (ring_of_integers l) p))
                             else ring_0 (fraction_ring(adic_completion_ring
                                            (ring_of_integers l) p)))) q =
                   if q = IMAGE (ITER c sg) w0
                   then ring_1 (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) q))
                   else ring_0 (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] ORBG_ITER_IMAGE_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; IMAGE_ITER_CLAUSES] THEN SIMP_TAC[RESTRICTION];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `p0 = {a | a IN ring_carrier(ring_of_integers (l:B ring)) /\
              (sg:B->B) a IN q}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[ITER; IMAGE_ITER_CLAUSES] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `p0:B->bool`;
    `ITER c (sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg)
       (RESTRICTION (prime_fibre (k,l) h v)
          (\p. if p = w0
               then ring_1 (fraction_ring(adic_completion_ring
                              (ring_of_integers l) p))
               else ring_0 (fraction_ring(adic_completion_ring
                              (ring_of_integers l) p))))`]
   ORBG_SIGMA_TENSOR_AT_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `p0:B->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (sg:B->B) p0 = IMAGE sg (IMAGE (ITER c sg) w0) <=>
    p0 = IMAGE (ITER c sg) w0`
  SUBST1_TAC THENL
   [EQ_TAC THENL [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
    MATCH_MP_TAC ORBG_FIBRE_SG_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `p0:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`; `sg:B->B`;
    `p0:B->bool`; `IMAGE (sg:B->B) p0`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM];
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1)] THEN
  COND_CASES_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]));;

(* The iterate of sigma_tensor of order the degree is the identity on the    *)
(* fibre ring (from SIGMA_GL_ITER_EXTENSION_DEGREE at a unipotent matrix).   *)

let ORBG_SIGMA_TENSOR_ITER_DEGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     x IN ring_carrier(completion_fibre (k,l) h v)
     ==> ITER (extension_degree(k,l) h) (sigma_tensor (k,l) h v sg) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
    `ring_mat2 (ring_1 (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
       (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)
       (ring_0 (completion_fibre (k,l) h v))
       (ring_1 (completion_fibre (k,l) h v))`]
   SIGMA_GL_ITER_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) v sg =
    ring_matrix_map (sigma_tensor (k,l) h v sg)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_ITER; RING_MATRIX_MAP_MAT2;
              RING_MAT2_EQ] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2));;

(* The idempotent of one prime w0 of the fibre and its iterates: the         *)
(* hypotheses of GL2_PRODUCT_RING_TWISTED_CONJUGATE_SAME_NORM.               *)

let ORBG_FIBRE_IDEMPOTENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\ w0 IN prime_fibre (k,l) h v
     ==> RESTRICTION (prime_fibre (k,l) h v)
           (\p. if p = w0
                then ring_1 (fraction_ring(adic_completion_ring
                               (ring_of_integers l) p))
                else ring_0 (fraction_ring(adic_completion_ring
                               (ring_of_integers l) p))) IN
         ring_carrier(completion_fibre (k,l) h v) /\
         !q. q IN prime_fibre (k,l) h v
             ==> ?j. j < extension_degree(k,l) h /\
                     !c. c < extension_degree(k,l) h
                         ==> ITER c (sigma_tensor (k,l) h v sg)
                               (RESTRICTION (prime_fibre (k,l) h v)
                                 (\p. if p = w0
                                      then ring_1 (fraction_ring
                                             (adic_completion_ring
                                               (ring_of_integers l) p))
                                      else ring_0 (fraction_ring
                                             (adic_completion_ring
                                               (ring_of_integers l) p)))) q =
                             if c = j
                             then ring_1 (fraction_ring(adic_completion_ring
                                            (ring_of_integers l) q))
                             else ring_0 (fraction_ring(adic_completion_ring
                                            (ring_of_integers l) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] PRIME_FIBRE_GALOIS_CYCLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (LABEL_TAC "uq")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `c:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] ORBG_SIGMA_TENSOR_INDICATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:num`; `q:B->bool`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "uq" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The plain decomposition over the fibre ring, prime by prime               *)
(* (ORB_GOOD_LOCAL at each prime above v) and glued.                         *)
(* ------------------------------------------------------------------------- *)

let ORBG_SEMILOCAL_PLAIN_AT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool)
    (cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v /\
     cn IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     x IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     ring_matrix_map (\z. z q) cn IN local_integral_set l q /\
     ring_matrix_map (\z. z q)
       (ring_matrix_scalar (completion_fibre (k,l) h v)
         (ring_sub (completion_fibre (k,l) h v)
           (ring_pow (completion_fibre (k,l) h v)
             (ring_matrix_trace (completion_fibre (k,l) h v) cn) 2)
           (ring_mul (completion_fibre (k,l) h v)
             (ring_of_num (completion_fibre (k,l) h v) 4)
             (ring_matrix_det (completion_fibre (k,l) h v) cn)))) IN
     local_integral_set l q /\
     ring_matrix_map (\z. z q)
       (group_mul (general_linear_group(completion_fibre (k,l) h v))
         (group_inv (general_linear_group(completion_fibre (k,l) h v)) x)
         (group_mul (general_linear_group(completion_fibre (k,l) h v)) cn x))
     IN local_integral_set l q
     ==> ?t y. t IN group_centralizer
                 (general_linear_group
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers l) q)))
                 {ring_matrix_map (\z. z q) cn} /\
               y IN local_integral_set l q /\
               y IN group_carrier
                 (general_linear_group
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers l) q))) /\
               ring_matrix_map (\z. z q) x =
               group_mul
                 (general_linear_group
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers l) q))) t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`\P:B->bool. fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) P)`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B) v`; `q:B->bool`]
   RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `\P:B->bool. fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) P)`; `q:B->bool`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_PRODUCT_RING_PROJECTION)) THEN
  ASM_REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `q:B->bool`;
    `ring_matrix_map
      (\z:(B->bool)->(num->B->bool)#(num->B->bool)->bool. z (q:B->bool))
      (cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`;
    `ring_matrix_map
      (\z:(B->bool)->(num->B->bool)#(num->B->bool)->bool. z (q:B->bool))
      (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`]
   ORB_GOOD_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t ->
          try fst(dest_const(rator(rator t))) = "ring_matrix_scalar"
          with Failure _ -> false)) (concl th))) THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
      MP_TAC(ISPECL
       [`completion_fibre (k:A ring,l:B ring) (h:A->B) v`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)`;
        `\z:(B->bool)->(num->B->bool)#(num->B->bool)->bool. z (q:B->bool)`;
        `cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
       GL2_DISCRIMINANT_MAP) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        not(is_forall(concl th)) &&
        can (find_term (fun t ->
          try fst(dest_const(rator(rator t))) = "group_inv"
          with Failure _ -> false)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((num->B->bool)#(num->B->bool)->bool)^2^2`
   (X_CHOOSE_THEN `y:((num->B->bool)#(num->B->bool)->bool)^2^2`
     STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`t:((num->B->bool)#(num->B->bool)->bool)^2^2`;
    `y:((num->B->bool)#(num->B->bool)->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [local_integral_set] o
    check (fun th ->
      is_var(lhand(concl th)) && fst(dest_var(lhand(concl th))) = "y")) THEN
  REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let ORBG_SEMILOCAL_PLAIN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     cn IN semilocal_integral_set (k,l) h v /\
     ring_matrix_scalar (completion_fibre (k,l) h v)
       (ring_sub (completion_fibre (k,l) h v)
         (ring_pow (completion_fibre (k,l) h v)
           (ring_matrix_trace (completion_fibre (k,l) h v) cn) 2)
         (ring_mul (completion_fibre (k,l) h v)
           (ring_of_num (completion_fibre (k,l) h v) 4)
           (ring_matrix_det (completion_fibre (k,l) h v) cn))) IN
     semilocal_integral_set (k,l) h v /\
     x IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     group_mul (general_linear_group(completion_fibre (k,l) h v))
       (group_inv (general_linear_group(completion_fibre (k,l) h v)) x)
       (group_mul (general_linear_group(completion_fibre (k,l) h v)) cn x) IN
     semilocal_integral_set (k,l) h v
     ==> ?t y. t IN group_centralizer
                 (general_linear_group(completion_fibre (k,l) h v)) {cn} /\
               y IN semilocal_integral_set (k,l) h v /\
               x = group_mul (general_linear_group(completion_fibre (k,l) h v))
                     t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `\P:B->bool. fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) P)`;
    `\P:B->bool. local_integral_set (l:B ring) P`;
    `cn:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   (INST_TYPE [`:2`,`:N`]
     GENERAL_LINEAR_GROUP_PRODUCT_RING_CENTRALIZER_DECOMPOSITION)) THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC ORBG_SEMILOCAL_PLAIN_AT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Several primes above v: GROUP_TWISTED_CENTRALIZER_DECOMPOSITION with the  *)
(* plain decomposition over the fibre ring and the Poincare series with the  *)
(* idempotent of one prime of the fibre.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBG_TWISTED_LOCAL_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     d IN semilocal_integral_set (k,l) h v /\
     ring_matrix_scalar (completion_fibre (k,l) h v)
       (ring_sub (completion_fibre (k,l) h v)
         (ring_pow (completion_fibre (k,l) h v)
           (ring_matrix_trace (completion_fibre (k,l) h v)
             (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h v))
                (ring_matrix_map (sigma_tensor (k,l) h v sg))
                (extension_degree(k,l) h) d)) 2)
         (ring_mul (completion_fibre (k,l) h v)
           (ring_of_num (completion_fibre (k,l) h v) 4)
           (ring_matrix_det (completion_fibre (k,l) h v)
             (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h v))
                (ring_matrix_map (sigma_tensor (k,l) h v sg))
                (extension_degree(k,l) h) d)))) IN
     semilocal_integral_set (k,l) h v /\
     x IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
     group_mul (general_linear_group(completion_fibre (k,l) h v))
       (group_inv (general_linear_group(completion_fibre (k,l) h v)) x)
       (group_mul (general_linear_group(completion_fibre (k,l) h v)) d
          (sigma_gl (k,l) h v sg x)) IN
     semilocal_integral_set (k,l) h v
     ==> ?t z. t IN {t | t IN group_carrier
                          (general_linear_group(completion_fibre (k,l) h v)) /\
                         group_mul (general_linear_group
                                     (completion_fibre (k,l) h v))
                           (group_mul (general_linear_group
                                        (completion_fibre (k,l) h v)) t d)
                           (group_inv (general_linear_group
                                        (completion_fibre (k,l) h v))
                              (sigma_gl (k,l) h v sg t)) = d} /\
               z IN semilocal_integral_set (k,l) h v /\
               x = group_mul (general_linear_group(completion_fibre (k,l) h v))
                     t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sigma_gl]) THEN REWRITE_TAC[sigma_gl] THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) v sg =
    ring_matrix_map (sigma_tensor (k,l) h v sg)`
  ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`]
    SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
        w IN group_carrier(general_linear_group
               (completion_fibre (k:A ring,l:B ring) (h:A->B) v))
        ==> ITER (extension_degree(k,l) h)
                 (ring_matrix_map (sigma_tensor (k,l) h v sg)) w = w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`;
      `w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
     SIGMA_GL_ITER_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B) v)
        ==> ITER (extension_degree(k,l) h) (sigma_tensor (k,l) h v sg) y = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBG_SIGMA_TENSOR_ITER_DEGREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a prime w0 above v *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    PRIME_FIBRE_SPLIT_COMPLETELY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) (h:A->B) v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `prime_fibre (k:A ring,l:B ring) (h:A->B) v HAS_SIZE
      extension_degree (k,l) h` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_EMPTY] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  (* membership in the integral set is decided at the components *)
  SUBGOAL_THEN
   `!e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
        e IN group_carrier(general_linear_group
               (completion_fibre (k:A ring,l:B ring) (h:A->B) v)) /\
        (!i. i IN prime_fibre (k,l) h v
             ==> ?w. w IN semilocal_integral_set (k,l) h v /\
                     ring_matrix_map (\z. z i) e =
                     ring_matrix_map (\z. z i) w)
        ==> e IN semilocal_integral_set (k,l) h v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "cp" (MP_TAC o SPEC `q:B->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
      (CONJUNCTS_THEN2 (MP_TAC o SPEC `q:B->bool` o CONJUNCT2)
                       SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(completion_fibre (k:A ring,l:B ring) (h:A->B) v)
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `ring_matrix_map (sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg)
     :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `extension_degree (k:A ring,l:B ring) (h:A->B)`;
    `semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v`;
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   GROUP_TWISTED_CENTRALIZER_DECOMPOSITION) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    STRIP_TAC THEN MATCH_MP_TAC ORBG_SEMILOCAL_PLAIN THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SIGMA_NORM_POW_IN_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] ORBG_FIBRE_IDEMPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,l:B ring) (h:A->B) v`;
    `\P:B->bool. fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) P)`;
    `sigma_tensor (k:A ring,l:B ring) (h:A->B) v sg`;
    `extension_degree (k:A ring,l:B ring) (h:A->B)`;
    `semilocal_integral_set (k:A ring,l:B ring) (h:A->B) v`;
    `RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) v)
       (\p. if p = (w0:B->bool)
            then ring_1 (fraction_ring(adic_completion_ring
                           (ring_of_integers l) p))
            else ring_0 (fraction_ring(adic_completion_ring
                           (ring_of_integers l) p)))`;
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `m:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   GL2_PRODUCT_RING_TWISTED_CONJUGATE_SAME_NORM) THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ORB_GOOD_TWISTED_LOCAL: the discriminant of the norm of d is an integral  *)
(* unit of the fibre ring (it is the image of that of c); then the two       *)
(* cases: one prime above v, or several.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBG_SIGMA_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v sg.
     sigma_gl (k,l) h v sg = ring_matrix_map (sigma_tensor (k,l) h v sg)`,
  REWRITE_TAC[FUN_EQ_THM; sigma_gl]);;

let ORB_GOOD_TWISTED_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
   (c:((num->A->bool)#(num->A->bool)->bool)^2^2)
   (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
   (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
   (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2). number_field k /\
   number_field l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\
   prime(extension_degree(k,l) h) /\ sg IN group_carrier(galois_group(k,l) h)
   /\ subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
   prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\ (!q. q IN
   prime_fibre (k,l) h v ==> ramification_index (ring_of_integers
   k,ring_of_integers l) h q = 1) /\ c IN local_integral_set k v /\
   ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
   (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) v))
   (ring_matrix_trace (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) (c)) 2) (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
   k) v)) (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers k)
   v)) 4) (ring_matrix_det (fraction_ring(adic_completion_ring
   (ring_of_integers k) v)) (c)))) IN local_integral_set k v /\ d IN
   semilocal_integral_set (k,l) h v /\ y IN semilocal_integral_set (k,l) h v /\
   ring_matrix_map (completion_fibre_hom (k,l) h v) (c) = group_mul
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (group_inv
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (y))
   (group_mul (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
   (sigma_norm_pow (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
   (ring_matrix_map (sigma_tensor (k,l) h v sg)) (extension_degree(k,l) h) (d))
   (y)) /\ x IN group_carrier (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\ group_mul
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (group_inv
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) x)
   (group_mul (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) d (sigma_gl
   (k,l) h v sg x)) IN semilocal_integral_set (k,l) h v ==> ?t z. t IN {t | t
   IN group_carrier (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\ group_mul
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) (group_mul
   (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) t (d))
   (group_inv (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) ((sigma_gl
   (k,l) h v sg) t)) = d} /\ z IN semilocal_integral_set (k,l) h v /\ x =
   group_mul (general_linear_group(completion_fibre (k,l) h
   v):(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `sg:B->B`]
    SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[ORBG_SIGMA_GL; SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `sigma_norm_pow
      (general_linear_group(completion_fibre (k:A ring,l:B ring) (h:A->B) v))
      (ring_matrix_map (sigma_tensor (k,l) h v sg))
      (extension_degree(k,l) h)
      (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
    semilocal_integral_set (k,l) h v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `sigma_norm_pow
      (general_linear_group(completion_fibre (k:A ring,l:B ring) (h:A->B) v))
      (ring_matrix_map (sigma_tensor (k,l) h v sg))
      (extension_degree(k,l) h)
      (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`;
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
   ORBG_NORM_DISCRIMINANT_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC
   `?w:B->bool. prime_fibre (k:A ring,l:B ring) (h:A->B) v = {w}`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    MATCH_MP_TAC ORBG_TWISTED_LOCAL_INERT THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_SING];
    MATCH_MP_TAC ORBG_TWISTED_LOCAL_SPLIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Rational elements and matrices are integral at almost all primes.         *)
(* ------------------------------------------------------------------------- *)

let ORBG_RATIONAL_ENTRY_INTEGRAL = prove
 (`!(k:A ring) a.
     number_field k /\ a IN ring_carrier k
     ==> FINITE
          {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(finite_adele_map (ring_of_integers k,k) I a p IN
                 ring_carrier
                  (subring_generated
                    (fraction_ring(adic_completion_ring
                       (ring_of_integers k) p))
                    (IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) p)
                             {b | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers k) p) b})
                           (ring_carrier
                             (adic_completion_ring
                               (ring_of_integers k) p)))))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (a:A) IN
    ring_carrier(finite_adele_ring (ring_of_integers k))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && not(is_eq(rand(concl th))))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) p`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT1));;

let ORBG_RATIONAL_ENTRIES_INTEGRAL = prove
 (`!(k:A ring) (W:A->bool).
     number_field k /\ FINITE W /\ W SUBSET ring_carrier k
     ==> FINITE
          {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(!a. a IN W
                     ==> finite_adele_map (ring_of_integers k,k) I a p IN
                         ring_carrier
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                               (ring_of_integers k) p))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers k) p)
                                     {b | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers k) p) b})
                                   (ring_carrier
                                     (adic_completion_ring
                                       (ring_of_integers k) p)))))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE
     (\a:A. {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~(finite_adele_map (ring_of_integers k,k) I a p IN
                   ring_carrier
                    (subring_generated
                      (fraction_ring(adic_completion_ring
                         (ring_of_integers k) p))
                      (IMAGE (ring_fractionate
                               (adic_completion_ring (ring_of_integers k) p)
                               {b | ring_regular
                                     (adic_completion_ring
                                       (ring_of_integers k) p) b})
                             (ring_carrier
                               (adic_completion_ring
                                 (ring_of_integers k) p)))))}) W)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBG_RATIONAL_ENTRY_INTEGRAL THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* at one prime: a rational matrix whose entries and those of its inverse    *)
(* are integral has its local image in the integral set                      *)

let ORBG_RATIONAL_MATRIX_AT = prove
 (`!(k:A ring) (m:A^2^2) (p:A->bool).
     number_field k /\ m IN group_carrier(general_linear_group k) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> finite_adele_map (ring_of_integers k,k) I (m$i$j) p IN
                ring_carrier
                 (subring_generated
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers k) p))
                   (IMAGE (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) p)
                            {b | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers k) p) b})
                          (ring_carrier
                            (adic_completion_ring
                              (ring_of_integers k) p)))) /\
                finite_adele_map (ring_of_integers k,k) I
                  ((group_inv (general_linear_group k) m)$i$j) p IN
                ring_carrier
                 (subring_generated
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers k) p))
                   (IMAGE (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) p)
                            {b | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers k) p) b})
                          (ring_carrier
                            (adic_completion_ring
                              (ring_of_integers k) p)))))
     ==> ring_matrix_map
           (\a. finite_adele_map (ring_of_integers k,k) I a p) m IN
         local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[local_integral_set; integral_units_set; integral_matrix_set;
              IN_ELIM_THM] THEN
  FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `(m:A^2^2) IN group_carrier(general_linear_group k)`))]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]);;

let ORBG_RATIONAL_LOCAL_INTEGRAL = prove
 (`!(k:A ring) (m:A^2^2).
     number_field k /\ m IN group_carrier(general_linear_group k)
     ==> FINITE
          {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(ring_matrix_map
                   (\a. finite_adele_map (ring_of_integers k,k) I a p) m IN
                 local_integral_set k p)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group k) (m:A^2^2) IN
    group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ABBREV_TAC `mi:A^2^2 = group_inv (general_linear_group k) m` THEN
  SUBGOAL_THEN `ring_matrix k (m:A^2^2) /\ ring_matrix k (mi:A^2^2)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{(m:A^2^2)$1$1, m$1$2, m$2$1, m$2$2,
      (mi:A^2^2)$1$1, mi$1$2, mi$2$1, mi$2$2}`]
   ORBG_RATIONAL_ENTRIES_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET;
                    EMPTY_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && not(is_eq(rand(concl th))))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ORBG_RATIONAL_MATRIX_AT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_1_2_2] THEN REPEAT CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]);;

(* the discriminant of an elliptic element of GL2 of a number field is not   *)
(* zero: otherwise half the trace would be a double root in k                *)

let ORBG_ELLIPTIC_DISCRIMINANT_UNIT = prove
 (`!(k:A ring) (c:A^2^2).
     number_field k /\ c IN gl2_elliptic_cell k
     ==> ring_matrix_scalar k
           (ring_sub k (ring_pow k (ring_matrix_trace k c) 2)
              (ring_mul k (ring_of_num k 4) (ring_matrix_det k c))):A^2^2 IN
         group_carrier(general_linear_group k)`,
  let half1 = prove
   (`!(r:A ring) t i2 t2.
       t IN ring_carrier r /\ i2 IN ring_carrier r /\
       t2 IN ring_carrier r /\
       t2 = ring_add r (ring_1 r) (ring_1 r) /\
       ring_mul r t2 i2 = ring_1 r
       ==> t = ring_add r (ring_mul r t i2) (ring_mul r t i2)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and half2 = prove
   (`!(r:A ring) t d i2 t2.
       t IN ring_carrier r /\ d IN ring_carrier r /\
       i2 IN ring_carrier r /\ t2 IN ring_carrier r /\
       ring_mul r t2 i2 = ring_1 r /\
       ring_sub r (ring_mul r t t) (ring_mul r (ring_mul r t2 t2) d) =
       ring_0 r
       ==> d = ring_mul r (ring_mul r t i2) (ring_mul r t i2)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gl2_elliptic_cell; IN_ELIM_THM;
              IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
               RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 2) (ring_inv k (ring_of_num k 2)) =
    ring_1 k:A`
  (LABEL_TAC "two") THENL
   [MATCH_MP_TAC RING_MUL_RINV THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; NUMBER_FIELD_RING_OF_NUM_EQ_0;
                 ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_trace k (c:A^2^2)`;
    `ring_matrix_det k (c:A^2^2)`; `ring_inv k (ring_of_num k 2):A`;
    `ring_of_num k 2:A`] half2) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET; RING_INV;
             RING_OF_NUM] THEN
    CONJ_TAC THENL [USE_THEN "two" ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0 k:A`)) THEN
    SIMP_TAC[RING_POW_2; RING_MATRIX_TRACE_IN_CARRIER] THEN
    SUBST1_TAC(ARITH_RULE `(4:num) = 2 * 2`) THEN
    REWRITE_TAC[RING_OF_NUM_MUL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_trace k (c:A^2^2)`;
    `ring_inv k (ring_of_num k 2):A`; `ring_of_num k 2:A`] half1) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_INV; RING_OF_NUM] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "two" ACCEPT_TAC] THEN
    SUBST1_TAC(ARITH_RULE `(2:num) = 1 + 1`) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_matrix_trace k (c:A^2^2))
               (ring_inv k (ring_of_num k 2))`;
    `ring_mul k (ring_matrix_trace k (c:A^2^2))
               (ring_inv k (ring_of_num k 2))`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM; RING_MATRIX_TRACE_IN_CARRIER]);;

(* the local and the semilocal components of a rational matrix *)

let ORBG_LOCAL_AT_RATIONAL = prove
 (`!(k:A ring) (p:A->bool) (c:A^2^2).
     local_at k p (ring_matrix_map (adele_map k) c) =
     ring_matrix_map (\a. finite_adele_map (ring_of_integers k,k) I a p) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN
  REWRITE_TAC[adele_map; SND]);;

let ORBG_SEMILOCAL_COMPONENT_RATIONAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool) (d:B^2^2).
     semilocal_component (k,l) h p
       ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j))
        :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
     ring_matrix_map (completion_fibre_map (k,l) h p) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[semilocal_component] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN
  REWRITE_TAC[adele_map; SND; semilocal_eval; completion_fibre_map;
              prime_fibre]);;

(* a matrix of GL2(l): its component in the fibre ring of p is integral for  *)
(* all p outside the contractions of finitely many primes of l               *)

let ORBG_RATIONAL_FIBRE_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (d:B^2^2).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     d IN group_carrier(general_linear_group l)
     ==> FINITE
          {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(ring_matrix_map (completion_fibre_map (k,l) h p) d IN
                 semilocal_integral_set (k,l) h p)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] ORBG_RATIONAL_LOCAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPEC
   `\q:B->bool. {x:A | x IN ring_carrier(ring_of_integers k) /\
                       (h:A->B) x IN q}` FINITE_IMAGE)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && not(is_eq(rand(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_matrix_map (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p)
      (d:B^2^2) IN
    group_carrier(general_linear_group(completion_fibre (k,l) h p))`
   (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [prime_fibre]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GEN_REWRITE_RULE I [IN_ELIM_THM] th]);
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    SUBGOAL_THEN
     `ring_matrix_map (\a. finite_adele_map (ring_of_integers l,l) I a q)
        (d:B^2^2) =
      ring_matrix_map (\y. y (q:B->bool))
        (ring_matrix_map
          (completion_fibre_map (k:A ring,l:B ring) (h:A->B) p) d)`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
      ASM_REWRITE_TAC[completion_fibre_map; RESTRICTION];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* ORB_RATIONAL_GOOD_PRIMES: the exceptional set is contained in the union   *)
(* of five finite sets (ramified primes; c; the discriminant of c; the       *)
(* contractions of the bad primes of d and of y).                            *)
(* ------------------------------------------------------------------------- *)

let ORB_RATIONAL_GOOD_PRIMES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
   galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
   sg IN group_carrier(galois_group(k,l) h) /\
   subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
   c IN gl2_elliptic_cell k /\
   d IN group_carrier(general_linear_group l) /\
   y IN group_carrier(general_linear_group l)
   ==> FINITE
    {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~((!q. q IN prime_fibre (k,l) h p
            ==> ramification_index
                  (ring_of_integers k,ring_of_integers l) h q = 1) /\
       local_at k p (ring_matrix_map (adele_map k) c) IN
       local_integral_set k p /\
       ring_matrix_scalar
        (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        (ring_sub
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (ring_pow
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (ring_matrix_trace
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (local_at k p (ring_matrix_map (adele_map k) c))) 2)
          (ring_mul
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (ring_of_num
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)) 4)
            (ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (local_at k p (ring_matrix_map (adele_map k) c))))) IN
       local_integral_set k p /\
       semilocal_component (k,l) h p
        ((lambda i j. SND((ring_matrix_map (adele_map l) d)$i$j))
         :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
       semilocal_integral_set (k,l) h p /\
       semilocal_component (k,l) h p
        ((lambda i j. SND((ring_matrix_map (adele_map l) y)$i$j))
         :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
       semilocal_integral_set (k,l) h p)}`,
  let fin5 = prove
   (`!(P:X->bool) Q A1 A2 A3 A4 A5.
        FINITE {p | P p /\ Q p /\ ~A1 p} /\
        FINITE {p | P p /\ Q p /\ ~A2 p} /\
        FINITE {p | P p /\ Q p /\ ~A3 p} /\
        FINITE {p | P p /\ Q p /\ ~A4 p} /\
        FINITE {p | P p /\ Q p /\ ~A5 p}
        ==> FINITE {p | P p /\ Q p /\
                        ~(A1 p /\ A2 p /\ A3 p /\ A4 p /\ A5 p)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FINITE_UNION] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN SMT_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ORBG_LOCAL_AT_RATIONAL; ORBG_SEMILOCAL_COMPONENT_RATIONAL] THEN
  SUBGOAL_THEN `(c:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
    REWRITE_TAC[gl2_elliptic_cell; IN_ELIM_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MATCH_MP_TAC fin5 THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FINITE_RAMIFIED) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; unramified; prime_fibre] THEN
    MESON_TAC[];
    MATCH_MP_TAC ORBG_RATIONAL_LOCAL_INTEGRAL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_scalar k
         (ring_sub k (ring_pow k (ring_matrix_trace k (c:A^2^2)) 2)
            (ring_mul k (ring_of_num k 4) (ring_matrix_det k c))):A^2^2`]
     ORBG_RATIONAL_LOCAL_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ORBG_ELLIPTIC_DISCRIMINANT_UNIT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `p:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `\a:A. finite_adele_map (ring_of_integers k,k) I a (p:A->bool)`;
      `c:A^2^2`] GL2_DISCRIMINANT_MAP) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ORBG_RATIONAL_FIBRE_INTEGRAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBG_RATIONAL_FIBRE_INTEGRAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ORB_GOOD_SECTION. The exceptional set is that of                          *)
(* ORB_RATIONAL_GOOD_PRIMES (for c, d and a conjugator y0 of the norm        *)
(* relation); outside it the two per-prime lemmas apply, the local norm      *)
(* relation coming from the global one (ORBG_LOCAL_NORM_CONJUGATE).          *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_orb_good_saved_interface;;
type_invention_error := cbd_orb_good_saved_tie;;
