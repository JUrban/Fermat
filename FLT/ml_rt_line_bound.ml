(* ========================================================================= *)
(* Lemmas for the cotangent bound of the rung that adds the line condition   *)
(* at a prime t other than p (FLT/ml_rt_line.ml): for a point of the         *)
(* smaller ring with Frobenius trace a at t and a root alpha of X^2 - a X +  *)
(* t over the pinned residual value z0, the cotangent space of the larger    *)
(* ring at the point exceeds that of the smaller ring by at most the length  *)
(* of l / (alpha^2 - 1). For rings that carry a representation the bound is  *)
(* proved in FLT/rungbound_line.ml from the module form of this file.        *)
(*                                                                           *)
(* The argument. A tangent vector at the point is a lift over the dual       *)
(* numbers of E = l / m^(n + 1): its Frobenius is F + eps C and an inertia   *)
(* element acts by 1 + eps X. The line condition gives a vector u with a     *)
(* unit coordinate modulo eps such that the columns of X and of F - z lie on *)
(* the line of u, z the root over z0; the trace of X is 0. So X is a         *)
(* multiple of one fixed matrix unit in the eigenbasis of F, X F = z X and   *)
(* F X = (a - z) X. The tame relation f s f^-1 = s^t on inertia gives        *)
(* F X F^-1 = t X, hence t (z^2 - 1) X = 0. One entry of X at a tame         *)
(* generator is therefore a linear functional on the tangent vectors that is *)
(* killed by alpha^2 - 1, and where it vanishes the lift is unramified at t, *)
(* a tangent vector of the smaller ring                                      *)
(* (PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL of FLT/ladderord.ml,      *)
(* PROCOUPLE_COTANGENT_FUNCTION_VANISHES_INERTIA of                          *)
(* FLT/levelbounds.ml).                                                      *)
(*                                                                           *)
(* Contents: the components of products and differences of dual numbers      *)
(* (DUAL_NUMBERS_RING_COMPONENTS); the scalar identities of the argument     *)
(* (ML_LINE_SHAPE_CHARPOLY, _UNIT, _KILL_UPPER, _KILL_LOWER); the module     *)
(* form ML_MODULE_LENGTH_QUOTIENT_LE_LINE, twin of                           *)
(* MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE; the trace at a point minus 2  *)
(* alpha is a unit (ML_PROCOUPLE_LINE_TRACE_UNIT).                           *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let ml_rt_line_bound_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/flatrep_padic.ml";;
needs "FLT/flattangent.ml";;
needs "FLT/ordline.ml";;
needs "FLT/flatordline.ml";;
needs "FLT/ordinaryline_lemmas.ml";;
type_invention_error := ml_rt_line_bound_saved_tie;;

let ml_rt_line_bound_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Differences and the two components of products and differences of dual    *)
(* numbers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let DUAL_NUMBERS_RING_SUB_PAIR = prove
 (`!(k:K ring) x y x' y'.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        x' IN ring_carrier k /\ y' IN ring_carrier k
        ==> ring_sub (dual_numbers_ring k) (x,y) (x',y') =
            (ring_sub k x x',ring_sub k y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`dual_numbers_ring(k:K ring)`; `(x:K,y:K)`; `(x':K,y':K)`;
                 `(ring_sub k x x':K,ring_sub k y y':K)`]
    RING_EQ_SUB_RADD) THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_SUB; PAIR_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN
  RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let DUAL_NUMBERS_RING_COMPONENTS = prove
 (`!(k:K ring).
        ring_homomorphism(dual_numbers_ring k,k) FST /\
        (!x y. FST(ring_mul (dual_numbers_ring k) x y) =
               ring_mul k (FST x) (FST y) /\
               SND(ring_mul (dual_numbers_ring k) x y) =
               ring_add k (ring_mul k (FST x) (SND y))
                          (ring_mul k (FST y) (SND x))) /\
        (!x y. x IN ring_carrier(dual_numbers_ring k) /\
               y IN ring_carrier(dual_numbers_ring k)
               ==> FST(ring_sub (dual_numbers_ring k) x y) =
                   ring_sub k (FST x) (FST y) /\
                   SND(ring_sub (dual_numbers_ring k) x y) =
                   ring_sub k (SND x) (SND y)) /\
        (!x. x IN ring_carrier(dual_numbers_ring k) <=>
             FST x IN ring_carrier k /\ SND x IN ring_carrier k) /\
        FST(ring_1(dual_numbers_ring k)) = ring_1 k /\
        SND(ring_1(dual_numbers_ring k)) = ring_0 k`,
  GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[dual_numbers_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
    REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[FORALL_PAIR_THM; DUAL_NUMBERS_RING; IN_CROSS; FST; SND] THEN
    SIMP_TAC[DUAL_NUMBERS_RING_SUB_PAIR; FST; SND]]);;

(* ------------------------------------------------------------------------- *)
(* The scalar identities. Throughout, (a0,a1) is a vector with a unit        *)
(* coordinate, the columns of the matrix (f11 f12; f21 f22) - z and of the   *)
(* matrix (x11 x12; x21 x22) are multiples of it (in cross product form),    *)
(* and (g11 g12; g21 g22) is the inverse of (f11 f12; f21 f22).              *)
(* ML_LINE_SHAPE_CHARPOLY: z is a root of the characteristic polynomial.     *)
(* ML_LINE_SHAPE_UNIT: if f11 - z is a unit then a0 is one, and if f22 - z   *)
(* is a unit then a1 is one.                                                 *)
(* ------------------------------------------------------------------------- *)

let ML_LINE_SHAPE_CHARPOLY = prove
 (`!(r:A ring) a0 a1 f11 f12 f21 f22 z.
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        f11 IN ring_carrier r /\ f12 IN ring_carrier r /\
        f21 IN ring_carrier r /\ f22 IN ring_carrier r /\
        z IN ring_carrier r /\
        (ring_unit r a0 \/ ring_unit r a1) /\
        ring_mul r a0 f21 = ring_mul r a1 (ring_sub r f11 z) /\
        ring_mul r a0 (ring_sub r f22 z) = ring_mul r a1 f12
        ==> ring_add r
              (ring_sub r (ring_mul r z z)
                          (ring_mul r (ring_add r f11 f22) z))
              (ring_sub r (ring_mul r f11 f22) (ring_mul r f12 f21)) =
            ring_0 r`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (MP_TAC o MATCH_MP RING_MUL_LINV) o
    check (is_disj o concl)) THEN
  RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV]);;

let ML_LINE_SHAPE_UNIT = prove
 (`!(r:A ring) a0 a1 f11 f12 f21 f22 z.
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        f11 IN ring_carrier r /\ f12 IN ring_carrier r /\
        f21 IN ring_carrier r /\ f22 IN ring_carrier r /\
        z IN ring_carrier r /\
        (ring_unit r a0 \/ ring_unit r a1) /\
        ring_mul r a0 f21 = ring_mul r a1 (ring_sub r f11 z) /\
        ring_mul r a0 (ring_sub r f22 z) = ring_mul r a1 f12
        ==> (ring_unit r (ring_sub r f11 z) ==> ring_unit r a0) /\
            (ring_unit r (ring_sub r f22 z) ==> ring_unit r a1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_MUL_EQ; RING_SUB]);;

(* ML_LINE_SHAPE_KILL_UPPER: when a0 is a unit, X is x12 times a fixed       *)
(* matrix, and the relation (F X G)12 = qn x12 with qn = det F gives         *)
(* qn (z^2 - 1) x12 = 0. With e = a1 / a0: X = x12 (-e 1; -e^2 e),           *)
(* F X = (f11 + e f12) X, z (f11 + e f12) = det F and z (g22 - e g12) = 1.   *)

let ML_LINE_SHAPE_KILL_UPPER = prove
 (`!(r:A ring) a0 a1 x11 x12 x21 x22 f11 f12 f21 f22 g12 g22 z qn.
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x11 IN ring_carrier r /\ x12 IN ring_carrier r /\
        x21 IN ring_carrier r /\ x22 IN ring_carrier r /\
        f11 IN ring_carrier r /\ f12 IN ring_carrier r /\
        f21 IN ring_carrier r /\ f22 IN ring_carrier r /\
        g12 IN ring_carrier r /\ g22 IN ring_carrier r /\
        z IN ring_carrier r /\ qn IN ring_carrier r /\
        ring_unit r a0 /\
        ring_mul r a0 x21 = ring_mul r a1 x11 /\
        ring_mul r a0 x22 = ring_mul r a1 x12 /\
        ring_mul r a0 f21 = ring_mul r a1 (ring_sub r f11 z) /\
        ring_mul r a0 (ring_sub r f22 z) = ring_mul r a1 f12 /\
        ring_add r x11 x22 = ring_0 r /\
        ring_add r (ring_mul r f11 g12) (ring_mul r f12 g22) = ring_0 r /\
        ring_add r (ring_mul r f21 g12) (ring_mul r f22 g22) = ring_1 r /\
        ring_sub r (ring_mul r f11 f22) (ring_mul r f12 f21) = qn /\
        ring_add r
          (ring_mul r (ring_add r (ring_mul r f11 x11) (ring_mul r f12 x21))
                      g12)
          (ring_mul r (ring_add r (ring_mul r f11 x12) (ring_mul r f12 x22))
                      g22) =
        ring_mul r qn x12
        ==> ring_mul r qn
              (ring_mul r (ring_sub r (ring_mul r z z) (ring_1 r)) x12) =
            ring_0 r /\
            (x12 = ring_0 r
             ==> x11 = ring_0 r /\ x21 = ring_0 r /\ x22 = ring_0 r)`,
  let cross = RING_RULE
   `!(r:A ring) w a0 a1 x y.
        w IN ring_carrier r /\ a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r w a0 = ring_1 r /\ ring_mul r a0 x = ring_mul r a1 y
        ==> x = ring_mul r (ring_mul r w a1) y`
  and cross2 = RING_RULE
   `!(r:A ring) w a0 a1 x y z.
        w IN ring_carrier r /\ a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r w a0 = ring_1 r /\
        ring_mul r a0 (ring_sub r x z) = ring_mul r a1 y
        ==> x = ring_add r z (ring_mul r (ring_mul r w a1) y)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w:A = ring_inv r a0` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r /\ ring_mul r w a0 = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `w:A`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x21 = ring_mul r (ring_mul r w a1) x11:A` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x22 = ring_mul r (ring_mul r w a1) x12:A` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f21 = ring_mul r (ring_mul r w a1) (ring_sub r f11 z):A`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a0:A` THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f22 = ring_add r z (ring_mul r (ring_mul r w a1) f12):A`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross2 THEN EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x11 = ring_neg r (ring_mul r (ring_mul r w a1) x12):A`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 r:A` &&
      can (find_term ((=) `x11:A`)) (concl th))) THEN
    RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      (can (find_term ((=) `g12:A`)) (concl th) ||
       rhs(concl th) = `qn:A`)))) THEN
    SUBGOAL_THEN `(ring_mul r w a1:A) IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SPEC_TAC(`ring_mul r w a1:A`,`e:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]]);;


(* ML_LINE_SHAPE_KILL_LOWER: the mirror, when a1 is a unit: with e = a0 / a1 *)
(* X = x21 (e -e^2; 1 -e), and the relation at the entry (2,1) gives         *)
(* qn (z^2 - 1) x21 = 0.                                                     *)

let ML_LINE_SHAPE_KILL_LOWER = prove
 (`!(r:A ring) a0 a1 x11 x12 x21 x22 f11 f12 f21 f22 g11 g21 z qn.
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x11 IN ring_carrier r /\ x12 IN ring_carrier r /\
        x21 IN ring_carrier r /\ x22 IN ring_carrier r /\
        f11 IN ring_carrier r /\ f12 IN ring_carrier r /\
        f21 IN ring_carrier r /\ f22 IN ring_carrier r /\
        g11 IN ring_carrier r /\ g21 IN ring_carrier r /\
        z IN ring_carrier r /\ qn IN ring_carrier r /\
        ring_unit r a1 /\
        ring_mul r a0 x21 = ring_mul r a1 x11 /\
        ring_mul r a0 x22 = ring_mul r a1 x12 /\
        ring_mul r a0 f21 = ring_mul r a1 (ring_sub r f11 z) /\
        ring_mul r a0 (ring_sub r f22 z) = ring_mul r a1 f12 /\
        ring_add r x11 x22 = ring_0 r /\
        ring_add r (ring_mul r f11 g11) (ring_mul r f12 g21) = ring_1 r /\
        ring_add r (ring_mul r f21 g11) (ring_mul r f22 g21) = ring_0 r /\
        ring_sub r (ring_mul r f11 f22) (ring_mul r f12 f21) = qn /\
        ring_add r
          (ring_mul r (ring_add r (ring_mul r f21 x11) (ring_mul r f22 x21))
                      g11)
          (ring_mul r (ring_add r (ring_mul r f21 x12) (ring_mul r f22 x22))
                      g21) =
        ring_mul r qn x21
        ==> ring_mul r qn
              (ring_mul r (ring_sub r (ring_mul r z z) (ring_1 r)) x21) =
            ring_0 r /\
            (x21 = ring_0 r
             ==> x11 = ring_0 r /\ x12 = ring_0 r /\ x22 = ring_0 r)`,
  let cross = RING_RULE
   `!(r:A ring) w a0 a1 x y.
        w IN ring_carrier r /\ a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r w a1 = ring_1 r /\ ring_mul r a0 y = ring_mul r a1 x
        ==> x = ring_mul r (ring_mul r w a0) y`
  and cross2 = RING_RULE
   `!(r:A ring) w a0 a1 x y z.
        w IN ring_carrier r /\ a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r w a1 = ring_1 r /\
        ring_mul r a0 y = ring_mul r a1 (ring_sub r x z)
        ==> x = ring_add r z (ring_mul r (ring_mul r w a0) y)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w:A = ring_inv r a1` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r /\ ring_mul r w a1 = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `w:A`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x11 = ring_mul r (ring_mul r w a0) x21:A` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a1:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x12 = ring_mul r (ring_mul r w a0) x22:A` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a1:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f11 = ring_add r z (ring_mul r (ring_mul r w a0) f21):A`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross2 THEN EXISTS_TAC `a1:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f12 = ring_mul r (ring_mul r w a0) (ring_sub r f22 z):A`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC cross THEN EXISTS_TAC `a1:A` THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x22 = ring_neg r (ring_mul r (ring_mul r w a0) x21):A`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 r:A` &&
      can (find_term ((=) `x22:A`)) (concl th))) THEN
    RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      (can (find_term ((=) `g11:A`)) (concl th) ||
       rhs(concl th) = `qn:A`)))) THEN
    SUBGOAL_THEN `(ring_mul r w a0:A) IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SPEC_TAC(`ring_mul r w a0:A`,`e:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* A line over the dual numbers. If rr s acts on the quotient of the plane   *)
(* over e[eps] by the line of u through the scalar z, the first components   *)
(* satisfy the cross relations over e; if moreover z = 1 and rr s = 1 modulo *)
(* eps, the columns of the eps-part of rr s are on the line of the first     *)
(* components of u.                                                          *)
(* ------------------------------------------------------------------------- *)

let ML_LINE_DUAL_NUMBERS_SHAPE = prove
 (`!(e:A ring) (rr:H->(A#A)^2^2) u z s.
        ring_matrix (dual_numbers_ring e) (rr s) /\
        u IN group_carrier
               (FST(free_module (dual_numbers_ring e) {i:num | i < 2})) /\
        (ring_unit (dual_numbers_ring e) (u 0) \/
         ring_unit (dual_numbers_ring e) (u 1)) /\
        z IN ring_carrier(dual_numbers_ring e) /\
        (!v. v IN group_carrier
                    (FST(free_module (dual_numbers_ring e) {i | i < 2}))
             ==> ?c. c IN ring_carrier(dual_numbers_ring e) /\
                     matrix_action (dual_numbers_ring e) rr s v =
                     group_mul
                       (FST(free_module (dual_numbers_ring e) {i | i < 2}))
                       (SND(free_module (dual_numbers_ring e) {i | i < 2})
                          z v)
                       (SND(free_module (dual_numbers_ring e) {i | i < 2})
                          c u))
        ==> FST(u 0) IN ring_carrier e /\ FST(u 1) IN ring_carrier e /\
            (ring_unit e (FST(u 0)) \/ ring_unit e (FST(u 1))) /\
            ring_mul e (FST(u 0)) (FST((rr s)$2$1)) =
            ring_mul e (FST(u 1)) (ring_sub e (FST((rr s)$1$1)) (FST z)) /\
            ring_mul e (FST(u 0)) (ring_sub e (FST((rr s)$2$2)) (FST z)) =
            ring_mul e (FST(u 1)) (FST((rr s)$1$2)) /\
            (FST z = ring_1 e /\ SND z = ring_0 e /\
             FST((rr s)$1$1) = ring_1 e /\ FST((rr s)$1$2) = ring_0 e /\
             FST((rr s)$2$1) = ring_0 e /\ FST((rr s)$2$2) = ring_1 e
             ==> ring_mul e (FST(u 0)) (SND((rr s)$2$1)) =
                 ring_mul e (FST(u 1)) (SND((rr s)$1$1)) /\
                 ring_mul e (FST(u 0)) (SND((rr s)$2$2)) =
                 ring_mul e (FST(u 1)) (SND((rr s)$1$2)))`,
  let dnc = prove
   (`!(k:K ring) x.
        x IN ring_carrier(dual_numbers_ring k)
        ==> FST x IN ring_carrier k /\ SND x IN ring_carrier k`,
    SIMP_TAC[DUAL_NUMBERS_RING_COMPONENTS]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL [`dual_numbers_ring (e:A ring)`; `rr:H->(A#A)^2^2`; `s:H`]
    MODULE_HOMOMORPHISM_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`dual_numbers_ring (e:A ring)`;
    `matrix_action (dual_numbers_ring (e:A ring)) (rr:H->(A#A)^2^2) s`;
    `u:num->A#A`; `z:A#A`] FREE_MODULE_2_LINE_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`dual_numbers_ring (e:A ring)`; `rr:H->(A#A)^2^2`; `s:H`;
                   i; j] MATRIX_ACTION_ENTRIES) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  SUBGOAL_THEN
   `(u:num->A#A) 0 IN ring_carrier(dual_numbers_ring e) /\
    u 1 IN ring_carrier(dual_numbers_ring e) /\
    ((rr:H->(A#A)^2^2) s)$1$1 IN ring_carrier(dual_numbers_ring e) /\
    (rr s)$1$2 IN ring_carrier(dual_numbers_ring e) /\
    (rr s)$2$1 IN ring_carrier(dual_numbers_ring e) /\
    (rr s)$2$2 IN ring_carrier(dual_numbers_ring e)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`dual_numbers_ring (e:A ring)`; `u:num->A#A`]
      FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`dual_numbers_ring (e:A ring)`; `(rr:H->(A#A)^2^2) s`]
      RING_MATRIX_2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP dnc th) with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_unit e (FST((u:num->A#A) 0)) \/ ring_unit e (FST(u 1))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `dual_numbers_ring (e:A ring)` THEN
    ASM_REWRITE_TAC[DUAL_NUMBERS_RING_COMPONENTS];
    ALL_TAC] THEN
  REMOVE_THEN "c1" (fun th ->
    MP_TAC(AP_TERM `FST:A#A->A` th) THEN MP_TAC(AP_TERM `SND:A#A->A` th)) THEN
  REMOVE_THEN "c2" (fun th ->
    MP_TAC(AP_TERM `FST:A#A->A` th) THEN MP_TAC(AP_TERM `SND:A#A->A` th)) THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING_COMPONENTS] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `SND(((rr:H->(A#A)^2^2) s)$2$1)`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `SND(((rr:H->(A#A)^2^2) s)$2$2)`)) (concl th)))] THEN
  ASM_REWRITE_TAC[] THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module form. H is a module of tangent vectors with the matrices       *)
(* lam x s over l / m^(d + 1) (the eps-parts of the lifts), additive in x    *)
(* and on the inertia subgroup isub, conjugated by the Frobenius matrix Fr,  *)
(* of trace 0 on isub, as in MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE of   *)
(* FLT/levelbounds.ml. Here in addition every lam x gm at the tame           *)
(* generator gm has its columns on a line (a0,a1) with a unit coordinate on  *)
(* which the columns of Fr - alpha lie too, alpha a root of the              *)
(* characteristic polynomial of Fr with a - 2 alpha a unit. Then H modulo    *)
(* the vectors with lam x = 0 on isub has length at most that of             *)
(* l / (alpha^2 - 1): the entry (1,2) of lam x gm, or the entry (2,1), is a  *)
(* functional killed by alpha^2 - 1 that vanishes only where lam x gm = 0.   *)
(* ------------------------------------------------------------------------- *)

let ML_MODULE_LENGTH_QUOTIENT_LE_LINE = prove
 (`!(l:L ring) m (G:E group) isub sg gm p q d (Fr:L^2^2) (Fr':L^2^2) a
    (H:B group) (e:L->B->B) (lam:B->E->(L->bool)^2^2) ksub alpha.
      PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
      isub subgroup_of G /\ sg IN group_carrier G /\ gm IN isub /\
      ring_of_num l p IN m /\
      (!t. t IN isub
           ==> ?w. w IN isub /\
                   group_pow G w (p EXP (SUC d)) =
                   group_mul G
                     (group_mul G (group_mul G sg t) (group_inv G sg))
                     (group_inv G (group_pow G t q))) /\
      (!t. t IN isub
           ==> ?j x w. x IN isub /\ w IN isub /\
                       t = group_mul G
                             (group_mul G (group_pow G gm j)
                                          (group_pow G x (p EXP (SUC d))))
                             (group_pow G w (p EXP (SUC d)))) /\
      ring_matrix l Fr /\ ring_matrix l Fr' /\
      ring_matrix_mul l Fr Fr' = ring_matrix_1 l /\
      ring_matrix_trace l Fr = a /\
      ring_matrix_det l Fr = ring_of_num l q /\
      ring_unit l (ring_of_num l q) /\
      module l (H,e) /\
      (!x s. x IN group_carrier H /\ s IN group_carrier G
             ==> ring_matrix (quotient_ring l (ideal_pow l m (SUC d)))
                   (lam x s)) /\
      (!x y s. x IN group_carrier H /\ y IN group_carrier H /\
               s IN group_carrier G
               ==> lam (group_mul H x y) s =
                   ring_matrix_add (quotient_ring l (ideal_pow l m (SUC d)))
                     (lam x s) (lam y s)) /\
      (!c x s. c IN ring_carrier l /\ x IN group_carrier H /\
               s IN group_carrier G
               ==> lam (e c x) s =
                   ring_matrix_mul (quotient_ring l (ideal_pow l m (SUC d)))
                     (ring_matrix_scalar
                        (quotient_ring l (ideal_pow l m (SUC d)))
                        (ring_coset l (ideal_pow l m (SUC d)) c))
                     (lam x s)) /\
      (!x s t. x IN group_carrier H /\ s IN isub /\ t IN isub
               ==> lam x (group_mul G s t) =
                   ring_matrix_add (quotient_ring l (ideal_pow l m (SUC d)))
                     (lam x s) (lam x t)) /\
      (!x t. x IN group_carrier H /\ t IN isub
             ==> lam x (group_mul G (group_mul G sg t) (group_inv G sg)) =
                 ring_matrix_mul (quotient_ring l (ideal_pow l m (SUC d)))
                   (ring_matrix_mul (quotient_ring l (ideal_pow l m (SUC d)))
                      (ring_matrix_map
                         (ring_coset l (ideal_pow l m (SUC d))) Fr)
                      (lam x t))
                   (ring_matrix_map
                      (ring_coset l (ideal_pow l m (SUC d))) Fr')) /\
      (!x t. x IN group_carrier H /\ t IN isub
             ==> ring_matrix_trace (quotient_ring l (ideal_pow l m (SUC d)))
                   (lam x t) =
                 ring_0 (quotient_ring l (ideal_pow l m (SUC d)))) /\
      submodule l (H,e) ksub /\
      (!x. x IN group_carrier H /\
           (!t. t IN isub
                ==> lam x t =
                    ring_matrix_scalar
                      (quotient_ring l (ideal_pow l m (SUC d)))
                      (ring_0 (quotient_ring l (ideal_pow l m (SUC d)))))
           ==> x IN ksub) /\
      alpha IN ring_carrier l /\
      ring_add l (ring_sub l (ring_pow l alpha 2) (ring_mul l a alpha))
                 (ring_of_num l q) = ring_0 l /\
      ring_unit l (ring_sub l a (ring_add l alpha alpha)) /\
      ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l) /\
      (!x. x IN group_carrier H
           ==> ?a0 a1.
                 a0 IN ring_carrier
                         (quotient_ring l (ideal_pow l m (SUC d))) /\
                 a1 IN ring_carrier
                         (quotient_ring l (ideal_pow l m (SUC d))) /\
                 (ring_unit (quotient_ring l (ideal_pow l m (SUC d))) a0 \/
                  ring_unit (quotient_ring l (ideal_pow l m (SUC d))) a1) /\
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d)))
                   a0 ((lam x gm)$2$1) =
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d)))
                   a1 ((lam x gm)$1$1) /\
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d)))
                   a0 ((lam x gm)$2$2) =
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d)))
                   a1 ((lam x gm)$1$2) /\
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d))) a0
                   (ring_coset l (ideal_pow l m (SUC d)) (Fr$2$1)) =
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d))) a1
                   (ring_sub (quotient_ring l (ideal_pow l m (SUC d)))
                      (ring_coset l (ideal_pow l m (SUC d)) (Fr$1$1))
                      (ring_coset l (ideal_pow l m (SUC d)) alpha)) /\
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d))) a0
                   (ring_sub (quotient_ring l (ideal_pow l m (SUC d)))
                      (ring_coset l (ideal_pow l m (SUC d)) (Fr$2$2))
                      (ring_coset l (ideal_pow l m (SUC d)) alpha)) =
                 ring_mul (quotient_ring l (ideal_pow l m (SUC d))) a1
                   (ring_coset l (ideal_pow l m (SUC d)) (Fr$1$2)))
      ==> finite_length_module l (quotient_module (H,e) ksub) /\
          module_length l (quotient_module (H,e) ksub) <=
          module_length l
            (quotient_module (ring_module l)
               (ideal_generated l
                  {ring_sub l (ring_pow l alpha 2) (ring_1 l)}))`,
  let xe i j = vsubst [i,`i:num`; j,`j:num`]
     `((lam:B->E->(L->bool)^2^2) x gm)$i$j`
  and fe i j = vsubst [i,`i:num`; j,`j:num`]
     `ring_coset (l:L ring) J ((Fr:L^2^2)$i$j)`
  and ge i j = vsubst [i,`i:num`; j,`j:num`]
     `ring_coset (l:L ring) J ((Fr':L^2^2)$i$j)`
  and i1 = `1` and i2 = `2` in
  let centry io jo =
    vsubst [fe io i1,`fa:L->bool`; fe io i2,`fb:L->bool`;
            ge i1 jo,`ga:L->bool`; ge i2 jo,`gb:L->bool`;
            xe i1 i1,`xa:L->bool`; xe i1 i2,`xb:L->bool`;
            xe i2 i1,`xc:L->bool`; xe i2 i2,`xd:L->bool`;
            xe io jo,`xo:L->bool`]
     `ring_add R
        (ring_mul R (ring_add R (ring_mul R fa xa) (ring_mul R fb xc)) ga)
        (ring_mul R (ring_add R (ring_mul R fa xb) (ring_mul R fb xd)) gb) =
      ring_mul (R:(L->bool)ring) (ring_of_num R q) xo`
  and kfact io jo ia ja ib jb =
    mk_forall(`x:B`,
      vsubst [xe io jo,`xo:L->bool`; xe ia ja,`xp:L->bool`;
              xe ib jb,`xq:L->bool`]
       `x IN group_carrier (H:B group)
        ==> ring_mul R
              (ring_coset l J (ring_sub l (ring_pow l alpha 2) (ring_1 l)))
              xo = ring_0 (R:(L->bool)ring) /\
            (xo = ring_0 R
             ==> (xp:L->bool) = ring_0 R /\ (xq:L->bool) = ring_0 R)`) in
  let kill_tac io jo (usel:thm->thm) (kth:thm) : tactic =
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `alpha:L`)) (concl th) &&
      can (find_term is_exists) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:L->bool` (X_CHOOSE_THEN `a1:L->bool`
      (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) THEN
    SUBGOAL_THEN
     `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm) /\
      (lam x gm)$1$1 IN ring_carrier R /\ (lam x gm)$1$2 IN ring_carrier R /\
      (lam x gm)$2$1 IN ring_carrier R /\ (lam x gm)$2$2 IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add R (((lam:B->E->(L->bool)^2^2) x gm)$1$1) ((lam x gm)$2$2) =
      ring_0 (R:(L->bool)ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:(L->bool)ring`; `(lam:B->E->(L->bool)^2^2) x gm`]
        RING_MATRIX_TRACE_DET_2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t ->
               try fst(dest_const t) = "ring_matrix_trace"
               with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (centry io jo) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:B`; io; jo] o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
        can (find_term (fun t ->
               try fst(dest_const t) = "ring_matrix_map"
               with Failure _ -> false)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      SIMP_TAC[RING_MATRIX_MUL_COMPONENT_2; RING_MATRIX_MAP_COMPONENT;
               RING_MATRIX_MUL; DIMINDEX_2; ARITH;
               ASSUME `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm)`;
               ASSUME `ring_matrix R
                        (ring_matrix_map (ring_coset (l:L ring) J)
                           (Fr:L^2^2))`;
               ASSUME `ring_matrix R
                        (ring_matrix_map (ring_coset (l:L ring) J)
                           (Fr':L^2^2))`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [(if io = i1 then `a0:L->bool` else `a1:L->bool`),
              `au:L->bool`] `ring_unit R (au:L->bool)`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`R:(L->bool)ring`; `a0:L->bool`; `a1:L->bool`;
        fe i1 i1; fe i1 i2; fe i2 i1; fe i2 i2;
        `ring_coset (l:L ring) J alpha`] ML_LINE_SHAPE_UNIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o usel) THEN
      SUBGOAL_THEN
       (vsubst [io,`i:num`]
         `ring_sub R (ring_coset l J ((Fr:L^2^2)$i$i)) (ring_coset l J alpha) =
          ring_coset l J (ring_sub l (Fr$i$i) alpha)`)
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:(L->bool)ring`; `a0:L->bool`; `a1:L->bool`;
      xe i1 i1; xe i1 i2; xe i2 i1; xe i2 i2;
      fe i1 i1; fe i1 i2; fe i2 i1; fe i2 i2;
      ge i1 jo; ge i2 jo; `ring_coset (l:L ring) J alpha`;
      `ring_of_num (R:(L->bool)ring) q`] kth) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kill") (LABEL_TAC "van")) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term (fun t ->
               try fst(dest_const t) = "ring_pow"
               with Failure _ -> false)) (lhs(concl th)) &&
        can (find_term ((=) `ring_coset (l:L ring) J`)) (lhs(concl th)))) THEN
      MP_TAC(ISPECL [`R:(L->bool)ring`; `ring_of_num (R:(L->bool)ring) q`]
        RING_MUL_LINV) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "kill" MP_TAC THEN RING_ATOMS_TAC THEN
      ASM_SIMP_TAC[RING_INV; RING_OF_NUM];
      ASM_SMT_TAC[]] in
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `J = ideal_pow (l:L ring) m (SUC d)` THEN
  ABBREV_TAC `R = quotient_ring (l:L ring) J` THEN
  SUBGOAL_THEN
   `integral_domain(l:L ring) /\ ring_ideal l J /\ ring_ideal l m /\
    ring_homomorphism(l,R) (ring_coset (l:L ring) J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PID]) THEN SIMP_TAC[];
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "R" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_length_module l (quotient_module (ring_module l)
    (J:L->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `?w:L. w IN ring_carrier l /\ ideal_generated l {w} = m`
    (X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC) THENL
     [FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
        GEN_REWRITE_RULE I [PID]) THEN
      ASM_SIMP_TAC[principal_ideal];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:L = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~field(l:L ring)` THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
      SUBGOAL_THEN `{ring_0 l} = (m:L->bool)` (fun th -> ASM_REWRITE_TAC[th])
        THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL] THEN
    MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num R (p EXP (SUC d)) = ring_0 (R:(L->bool)ring)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(l,R) (ring_coset (l:L ring) J)`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `p EXP (SUC d)`) THEN
    EXPAND_TAC "R" THEN
    SIMP_TAC[QUOTIENT_RING_0; ASSUME `ring_ideal l (J:L->bool)`] THEN
    SIMP_TAC[RING_COSET_EQ_IDEAL; ASSUME `ring_ideal l (J:L->bool)`;
      RING_OF_NUM] THEN
    REWRITE_TAC[RING_OF_NUM_EXP] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isub SUBSET group_carrier (G:E group) /\
    (!x y. x IN isub /\ y IN isub ==> group_mul G x y IN isub) /\
    (!x. x IN isub ==> group_inv G x IN isub) /\
    group_id G IN isub /\
    (!x n. x IN isub ==> group_pow G x n IN isub)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[IN_SUBGROUP_POW]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(Fr:L^2^2)$1$1 IN ring_carrier l /\ Fr$1$2 IN ring_carrier l /\
    Fr$2$1 IN ring_carrier l /\ Fr$2$2 IN ring_carrier l /\
    (Fr':L^2^2)$1$1 IN ring_carrier l /\ Fr'$1$2 IN ring_carrier l /\
    Fr'$2$1 IN ring_carrier l /\ Fr'$2$2 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_matrix (l:L ring) (Fr:L^2^2)`) THEN
    MP_TAC(ASSUME `ring_matrix (l:L ring) (Fr':L^2^2)`) THEN
    REWRITE_TAC[RING_MATRIX_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((Fr:L^2^2)$1$1) ((Fr':L^2^2)$1$1))
               (ring_mul l (Fr$1$2) (Fr'$2$1)) = ring_1 l /\
    ring_add l (ring_mul l (Fr$1$1) (Fr'$1$2))
               (ring_mul l (Fr$1$2) (Fr'$2$2)) = ring_0 l /\
    ring_add l (ring_mul l (Fr$2$1) (Fr'$1$1))
               (ring_mul l (Fr$2$2) (Fr'$2$1)) = ring_0 l /\
    ring_add l (ring_mul l (Fr$2$1) (Fr'$1$2))
               (ring_mul l (Fr$2$2) (Fr'$2$2)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `\M:L^2^2. M$1$1,M$1$2,M$2$1,M$2$2` o
      check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_matrix_1 (l:L ring):L^2^2`)) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT_2; RING_MATRIX_1_COMPONENT;
                 DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((Fr:L^2^2)$1$1) (Fr$2$2))
               (ring_mul l (Fr$1$2) (Fr$2$1)) = ring_of_num l q /\
    ring_add l (Fr$1$1) (Fr$2$2) = a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_of_num (l:L ring) q`)) THEN
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`l:L ring`; `\i j. (Fr:L^2^2)$i$j`]
        RING_DET_NUMSEG_2)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `a:L`)) THEN
      REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`l:L ring`; `\i. (Fr:L^2^2)$i$i`]
        RING_SUM_1_2)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!t:E. t IN isub ==> t IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ASSUME `isub SUBSET group_carrier (G:E group)`) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x s. x IN group_carrier H /\ s IN group_carrier G
          ==> ((lam:B->E->(L->bool)^2^2) x s)$1$1 IN ring_carrier R /\
              (lam x s)$1$2 IN ring_carrier R /\
              (lam x s)$2$1 IN ring_carrier R /\
              (lam x s)$2$2 IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM RING_MATRIX_2] THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x i j. x IN group_carrier H /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> (!t. t IN isub
                ==> ?n. ((lam:B->E->(L->bool)^2^2) x t)$i$j =
                        ring_mul R (ring_of_num R n) ((lam x gm)$i$j)) /\
           (lam x (group_mul G (group_mul G sg gm) (group_inv G sg)))$i$j =
           ring_mul R (ring_of_num R q) ((lam x gm)$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `R:(L->bool)ring`; `isub:E->bool`; `sg:E`;
                   `gm:E`; `p:num`; `q:num`; `SUC d`;
                   `\t. ((lam:B->E->(L->bool)^2^2) x t)$i$j`]
      INERTIA_ADDITIVE_FUNCTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:E` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_matrix R ((lam:B->E->(L->bool)^2^2) x t)` MP_TAC
        THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`y:E`; `z:E`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `gm:E`) o
        BETA_RULE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN group_carrier H /\
        ((lam:B->E->(L->bool)^2^2) x gm)$1$1 = ring_0 R /\
        (lam x gm)$1$2 = ring_0 R /\ (lam x gm)$2$1 = ring_0 R
        ==> x IN ksub`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(gm:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `((lam:B->E->(L->bool)^2^2) x gm)$2$2 = ring_0 R`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `gm:E`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_trace"
                                 with _ -> false)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`R:(L->bool)ring`;
        `\i. ((lam:B->E->(L->bool)^2^2) x gm)$i$i`] RING_SUM_1_2)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_scalar"
                               with _ -> false)) (concl th) &&
      can (find_term ((=) `ksub:B->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[COND_ID] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((lam:B->E->(L->bool)^2^2) x t)$i$j = ring_0 R`
    (fun th -> SIMP_TAC[th; ARITH]) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `i:num`; `j:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_exists t)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t:E` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    SUBGOAL_THEN `((lam:B->E->(L->bool)^2^2) x gm)$i$j = ring_0 R`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]];
    ALL_TAC]) THEN
  (MAP_EVERY (fun th -> ASSUME_TAC(MATCH_MP th
     (ASSUME `ring_homomorphism (l,R) (ring_coset (l:L ring) J)`)))
    [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW;
     RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_0;
     RING_HOMOMORPHISM_1] THEN
  SUBGOAL_THEN
   `!x:L. x IN ring_carrier l ==> ring_coset l J x IN ring_carrier R`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism (l,R) (ring_coset (l:L ring) J)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_mul R (ring_coset l J ((Fr:L^2^2)$1$1))
                           (ring_coset l J ((Fr':L^2^2)$1$1)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr'$2$1))) = ring_1 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$1$1))
                           (ring_coset l J (Fr'$1$2)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr'$2$2))) = ring_0 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$2$1))
                           (ring_coset l J (Fr'$1$1)))
               (ring_mul R (ring_coset l J (Fr$2$2))
                           (ring_coset l J (Fr'$2$1))) = ring_0 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$2$1))
                           (ring_coset l J (Fr'$1$2)))
               (ring_mul R (ring_coset l J (Fr$2$2))
                           (ring_coset l J (Fr'$2$2))) = ring_1 R /\
    ring_sub R (ring_mul R (ring_coset l J (Fr$1$1))
                           (ring_coset l J (Fr$2$2)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr$2$1))) = ring_of_num R q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(AP_TERM `ring_coset (l:L ring) J` th) THEN
      ASM_SIMP_TAC[RING_MUL] THEN NO_TAC);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x i j. x IN group_carrier H /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> (ring_matrix_mul R
              (ring_matrix_mul R
                 (ring_matrix_map (ring_coset l J) (Fr:L^2^2))
                 ((lam:B->E->(L->bool)^2^2) x gm))
              (ring_matrix_map (ring_coset l J) (Fr':L^2^2)))$i$j =
           ring_mul R (ring_of_num R q) ((lam x gm)$i$j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `gm:E`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_map"
                               with _ -> false)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `i:num`; `j:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_exists t)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(gm:E) IN group_carrier G /\ (a:L) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `a:L`)) THEN
    MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l alpha 2) (ring_1 l) IN ring_carrier (l:L ring) /\
    ring_coset l J alpha IN ring_carrier R /\
    ring_coset l J ((Fr:L^2^2)$1$1) IN ring_carrier R /\
    ring_coset l J (Fr$1$2) IN ring_carrier R /\
    ring_coset l J (Fr$2$1) IN ring_carrier R /\
    ring_coset l J (Fr$2$2) IN ring_carrier R /\
    ring_coset l J ((Fr':L^2^2)$1$1) IN ring_carrier R /\
    ring_coset l J (Fr'$1$2) IN ring_carrier R /\
    ring_coset l J (Fr'$2$1) IN ring_carrier R /\
    ring_coset l J (Fr'$2$2) IN ring_carrier R /\
    ring_matrix R (ring_matrix_map (ring_coset l J) (Fr:L^2^2)) /\
    ring_matrix R (ring_matrix_map (ring_coset l J) (Fr':L^2^2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit R (ring_of_num R q) /\
    ring_coset (l:L ring) J (ring_sub l (ring_pow l alpha 2) (ring_1 l)) =
    ring_sub R (ring_mul R (ring_coset l J alpha) (ring_coset l J alpha))
               (ring_1 R)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `R:(L->bool)ring`; `ring_coset (l:L ring) J`;
                     `ring_of_num (l:L ring) q`]
        RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_POW; RING_1] THEN RING_ATOMS_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `J:L->bool`] QUOTIENT_RING_MODULE_OPERATIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit l (ring_sub l ((Fr:L^2^2)$1$1) alpha) \/
    ring_unit l (ring_sub l (Fr$2$2) alpha)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `{x:L | x IN ring_carrier l /\ ~(ring_unit l x)}`;
      `ring_sub l ((Fr:L^2^2)$1$1) alpha`;
      `ring_sub l ((Fr:L^2^2)$2$2) alpha`] IN_RING_IDEAL_ADD) THEN
    ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_add l (ring_sub l ((Fr:L^2^2)$1$1) alpha)
                 (ring_sub l (Fr$2$2) alpha) =
      ring_sub l a (ring_add l alpha alpha)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `a:L`)) THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN CONV_TAC TAUT;
    ALL_TAC]) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [SUBGOAL_THEN (kfact i1 i2 i1 i1 i2 i1) ASSUME_TAC THENL
     [kill_tac i1 i2 CONJUNCT1 ML_LINE_SHAPE_KILL_UPPER; ALL_TAC] THEN
    MATCH_MP_TAC PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL THEN
    MAP_EVERY EXISTS_TAC
     [`m:L->bool`; `\x:B. ((lam:B->E->(L->bool)^2^2) x gm)$1$2`; `d:num`];
    SUBGOAL_THEN (kfact i2 i1 i1 i1 i1 i2) ASSUME_TAC THENL
     [kill_tac i2 i1 CONJUNCT2 ML_LINE_SHAPE_KILL_LOWER; ALL_TAC] THEN
    MATCH_MP_TAC PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL THEN
    MAP_EVERY EXISTS_TAC
     [`m:L->bool`; `\x:B. ((lam:B->E->(L->bool)^2^2) x gm)$2$1`; `d:num`]] THEN
  (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; GROUP_HOMOMORPHISM;
                 SUBSET; FORALL_IN_IMAGE] THEN
     ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
       MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
       ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2; ARITH];
       MAP_EVERY X_GEN_TAC [`c:L`; `x:B`] THEN STRIP_TAC THEN
       ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; LAMBDA_BETA; DIMINDEX_2; ARITH]];
     X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
     X_GEN_TAC `x:B` THEN STRIP_TAC THEN
     FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `ksub:B->bool`)) (concl th) &&
       not(can (find_term is_forall)
             (lhand(snd(strip_forall(concl th))))))) THEN
     ASM_SMT_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The trace at the point minus 2 alpha is a unit: residually the matrix of  *)
(* sg has the root z0 of its characteristic polynomial and determinant       *)
(* different from z0 * z0, so its trace is not 2 z0.                         *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_line_bound_saved_interface;;
type_invention_error := ml_rt_line_bound_saved_tie;;
