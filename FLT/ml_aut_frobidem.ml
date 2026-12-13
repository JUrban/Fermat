(* ========================================================================= *)
(* The spectral idempotent of a 2 x 2 matrix whose characteristic polynomial *)
(* has two different roots in the residue field of a complete local ring.    *)
(*                                                                           *)
(* Let m be a 2 x 2 matrix over a commutative ring r and let al, be be two   *)
(* elements with al + be = tr(m), al be = det(m) and be - al a unit, so that *)
(* the characteristic polynomial X^2 - tr(m) X + det(m) is (X - al)(X - be). *)
(* Then e = (m - al) / (be - al) is an idempotent matrix of trace 1 and      *)
(* determinant 0 that commutes with m, with m e = e m = be e: it is the      *)
(* projector onto the eigenspace of be along that of al.                     *)
(*                                                                           *)
(*   RING_MAT2_SPECTRAL_IDEMPOTENT      the statement for m written with     *)
(*                                      ring_mat2 and e written out          *)
(*   RING_MATRIX_SPECTRAL_IDEMPOTENT_2  the statement for any 2 x 2 matrix   *)
(*   RESIDUE_MAP_QUADRATIC_ROOTS_LIFT   over a ring a that is complete for   *)
(*       the kernel of a residue map pa : a -> k, a monic quadratic X^2 -    *)
(*       t X + n whose reduction has two different roots x, y in k has       *)
(*       roots al, be in a over x, y, with al + be = t, al be = n and        *)
(*       be - al a unit (Hensel's lemma for a quadratic)                     *)
(*   MLT3_FROB_IDEMPOTENT               over a complete local ring a with    *)
(*       residue map pa, a 2 x 2 matrix fm whose reduction has trace x + y   *)
(*       and determinant x y with x, y different elements of k has an        *)
(*       idempotent e of trace 1 and a root b over y with                    *)
(*       e (fm - c) = (b - c) e for every scalar c.                          *)
(*                                                                           *)
(* Proofs. The identities between 2 x 2 matrices are reduced to their        *)
(* entries (RING_MAT2_NORM_TAC, RING_MAT2_EQ_TAC of Library/mat2_algebra.ml) *)
(* and proved by RING_TAC from the three equations on al, be and the inverse *)
(* u of be - al; they are instances of the theorem of Cayley and Hamilton,   *)
(* (m - al)(m - be) = 0. The roots are lifted by RING_QUADRATIC_HENSEL       *)
(* (Algebra/completelocal.ml), applied to lifts of x and y; the difference   *)
(* of the lifted roots is a unit because its residue y - x is not zero.      *)
(* The hypothesis noetherian_ring a of the last theorem is not used.         *)
(*                                                                           *)
(* Needs lines: Library/mat2_algebra.ml (the two tactics; it loads           *)
(* Library/matrix_groups.ml: ring_matrix, ring_mat2, traces, determinants),  *)
(* Algebra/completelocal.ml (RING_QUADRATIC_HENSEL), FLT/artinlocal.ml       *)
(* (residue_map and RESIDUE_MAP_UNIT).                                       *)
(*                                                                           *)
(* type_invention_error is switched off around the needs lines and is on for *)
(* the text of this file; the value on entry is put back at the end. The     *)
(* file sets the numeral priority to num after its needs lines and restores  *)
(* the interface of the caller at the end.                                   *)
(* ========================================================================= *)

let ml_aut_frobidem_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := true;;

let ml_aut_frobidem_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The spectral idempotent, for a matrix written with ring_mat2. The inverse *)
(* u of be - al is a variable, so that the statement is one of rings alone.  *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_SPECTRAL_IDEMPOTENT = prove
 (`!(r:A ring) a b c d al be u e.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        al IN ring_carrier r /\ be IN ring_carrier r /\
        u IN ring_carrier r /\
        ring_add r al be = ring_add r a d /\
        ring_mul r al be = ring_sub r (ring_mul r a d) (ring_mul r b c) /\
        ring_mul r u (ring_sub r be al) = ring_1 r /\
        e = ring_mat2 (ring_mul r u (ring_sub r a al)) (ring_mul r u b)
                      (ring_mul r u c) (ring_mul r u (ring_sub r d al))
        ==> ring_matrix r e /\
            ring_matrix_trace r e = ring_1 r /\
            ring_matrix_det r e = ring_0 r /\
            ring_matrix_mul r e e = e /\
            (!x. x IN ring_carrier r
                 ==> ring_matrix_mul r e
                       (ring_matrix_add r (ring_mat2 a b c d)
                          (ring_matrix_scalar r (ring_neg r x))) =
                     ring_matrix_mul r
                       (ring_matrix_scalar r (ring_sub r be x)) e) /\
            (!x. x IN ring_carrier r
                 ==> ring_matrix_mul r
                       (ring_matrix_add r (ring_mat2 a b c d)
                          (ring_matrix_scalar r (ring_neg r x))) e =
                     ring_matrix_mul r
                       (ring_matrix_scalar r (ring_sub r be x)) e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    RING_MAT2_NORM_TAC THEN RING_TAC;
    RING_MAT2_NORM_TAC THEN RING_TAC;
    RING_MAT2_EQ_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN RING_MAT2_EQ_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN RING_MAT2_EQ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same for any 2 x 2 matrix m over r: if al + be = tr(m), al be =       *)
(* det(m) and u (be - al) = 1, there is an idempotent e of trace 1 and       *)
(* determinant 0 with e (m - c) = (m - c) e = (be - c) e for every c.        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SPECTRAL_IDEMPOTENT_2 = prove
 (`!(r:A ring) (m:A^2^2) al be u.
        ring_matrix r m /\ al IN ring_carrier r /\ be IN ring_carrier r /\
        u IN ring_carrier r /\
        ring_add r al be = ring_matrix_trace r m /\
        ring_mul r al be = ring_matrix_det r m /\
        ring_mul r u (ring_sub r be al) = ring_1 r
        ==> ?e. ring_matrix r e /\
                ring_matrix_trace r e = ring_1 r /\
                ring_matrix_det r e = ring_0 r /\
                ring_matrix_mul r e e = e /\
                (!c. c IN ring_carrier r
                     ==> ring_matrix_mul r e
                           (ring_matrix_add r m
                              (ring_matrix_scalar r (ring_neg r c))) =
                         ring_matrix_mul r
                           (ring_matrix_scalar r (ring_sub r be c)) e) /\
                (!c. c IN ring_carrier r
                     ==> ring_matrix_mul r
                           (ring_matrix_add r m
                              (ring_matrix_scalar r (ring_neg r c))) e =
                         ring_matrix_mul r
                           (ring_matrix_scalar r (ring_sub r be c)) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  ABBREV_TAC
   `e:A^2^2 =
    ring_mat2 (ring_mul r u (ring_sub r ((m:A^2^2)$1$1) al))
              (ring_mul r u (m$1$2))
              (ring_mul r u (m$2$1))
              (ring_mul r u (ring_sub r (m$2$2) al))` THEN
  EXISTS_TAC `e:A^2^2` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`;
    `(m:A^2^2)$2$2`; `al:A`; `be:A`; `u:A`; `e:A^2^2`]
   RING_MAT2_SPECTRAL_IDEMPOTENT) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma for a quadratic over a ring that is complete for the       *)
(* kernel of a residue map: two different roots of the reduction lift to     *)
(* roots whose difference is a unit.                                         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUADRATIC_ROOTS_LIFT = prove
 (`!(a:A ring) (k:K ring) (pa:A->K) t n x y.
        residue_map (a,k) pa /\ adically_complete a (ring_kernel (a,k) pa) /\
        t IN ring_carrier a /\ n IN ring_carrier a /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        pa t = ring_add k x y /\ pa n = ring_mul k x y
        ==> ?al be. al IN ring_carrier a /\ be IN ring_carrier a /\
                    ring_add a al be = t /\ ring_mul a al be = n /\
                    pa al = x /\ pa be = y /\
                    ring_unit a (ring_sub a be al)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL) THEN
  SUBGOAL_THEN
   `ring_homomorphism (a:A ring,k:K ring) pa /\
    IMAGE pa (ring_carrier a) = ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  SUBGOAL_THEN
   `?x0 y0:A. x0 IN ring_carrier a /\ y0 IN ring_carrier a /\
              (pa:A->K) x0 = x /\ pa y0 = y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `IMAGE (pa:A->K) (ring_carrier a) = ring_carrier k`) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:K` th) THEN MP_TAC(SPEC `y:K` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `ring_kernel (a:A ring,k:K ring) pa`; `t:A`; `n:A`;
    `x0:A`; `y0:A`] RING_QUADRATIC_HENSEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_RING_KERNEL_SUB; RING_ADD; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (X_CHOOSE_THEN `be:A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `be:A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `pa:A->K`; `al:A`; `x0:A`]
    IN_RING_KERNEL_SUB) THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `pa:A->K`; `be:A`; `y0:A`]
    IN_RING_KERNEL_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `pa:A->K`; `ring_sub a be al:A`]
    RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The idempotent of a matrix over a complete local ring whose reduction has *)
(* two different eigenvalues x, y in the residue field (for a Frobenius      *)
(* matrix: the projector onto the line where it is congruent to y).          *)
(* ------------------------------------------------------------------------- *)

let MLT3_FROB_IDEMPOTENT = prove
 (`!(a:B ring) (k:K ring) (pa:B->K) (fm:B^2^2) x y.
        residue_map (a,k) pa /\ noetherian_ring a /\
        adically_complete a (ring_kernel (a,k) pa) /\ ring_matrix a fm /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k (ring_matrix_map pa fm) = ring_add k x y /\
        ring_matrix_det k (ring_matrix_map pa fm) = ring_mul k x y
        ==> ?(e:B^2^2) b. ring_matrix a e /\ b IN ring_carrier a /\
                pa b = y /\ ring_matrix_trace a e = ring_1 a /\
                ring_matrix_mul a e e = e /\
                (!c. c IN ring_carrier a
                     ==> ring_matrix_mul a e (ring_matrix_add a fm
                           (ring_matrix_scalar a (ring_neg a c))) =
                         ring_matrix_mul a
                           (ring_matrix_scalar a (ring_sub a b c)) e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (a:B ring,k:K ring) pa` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:B ring`; `k:K ring`; `pa:B->K`; `ring_matrix_trace a (fm:B^2^2)`;
    `ring_matrix_det a (fm:B^2^2)`; `x:K`; `y:K`]
   RESIDUE_MAP_QUADRATIC_ROOTS_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `fm:B^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`; `fm:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:B` (X_CHOOSE_THEN `be:B`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`a:B ring`; `fm:B^2^2`; `al:B`; `be:B`;
    `ring_inv a (ring_sub a be al):B`]
   RING_MATRIX_SPECTRAL_IDEMPOTENT_2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL_LINV]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e:B^2^2`; `be:B`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the setting of type_invention_error.            *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_frobidem_saved_interface;;
type_invention_error := ml_aut_frobidem_saved_tie;;
