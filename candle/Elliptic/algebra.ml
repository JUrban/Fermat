(* ========================================================================= *)
(* Generic algebraic constructions used in the elliptic curve development.   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind_struct.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_algebra_iface = !the_interface;;
let ellport_algebra_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring r[y]/(y^2 + p * y - q) for p and q in r, represented as pairs    *)
(* (x,y) standing for x + y * Y, cf. quadratic_extension in EC/x25519.ml.    *)
(* ------------------------------------------------------------------------- *)

let quadratic_ring = new_definition
 `quadratic_ring (r:A ring) (p:A,q:A) =
        ring(ring_carrier r CROSS ring_carrier r,
             (ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r),
             (\(x,y). ring_neg r x,ring_neg r y),
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
             (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                           (ring_mul r q (ring_mul r y1 y2)),
                ring_sub r (ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
                           (ring_mul r p (ring_mul r y1 y2))))`;;

let QUADRATIC_RING = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_carrier(quadratic_ring r (p,q)) =
            ring_carrier r CROSS ring_carrier r /\
            ring_0(quadratic_ring r (p,q)) = (ring_0 r,ring_0 r) /\
            ring_1(quadratic_ring r (p,q)) = (ring_1 r,ring_0 r) /\
            ring_neg(quadratic_ring r (p,q)) =
              (\(x,y). ring_neg r x,ring_neg r y) /\
            ring_add(quadratic_ring r (p,q)) =
              (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
            ring_mul(quadratic_ring r (p,q)) =
              (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                           (ring_mul r q (ring_mul r y1 y2)),
                ring_sub r (ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
                           (ring_mul r p (ring_mul r y1 y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl quadratic_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM quadratic_ring] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

let QUADRATIC_RING_CLAUSES = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> (!x y. (x,y) IN ring_carrier(quadratic_ring r (p,q)) <=>
                   x IN ring_carrier r /\ y IN ring_carrier r) /\
            ring_0(quadratic_ring r (p,q)) = (ring_0 r,ring_0 r) /\
            ring_1(quadratic_ring r (p,q)) = (ring_1 r,ring_0 r) /\
            (!x y. ring_neg(quadratic_ring r (p,q)) (x,y) =
                   (ring_neg r x,ring_neg r y)) /\
            (!x1 y1 x2 y2.
                ring_add(quadratic_ring r (p,q)) (x1,y1) (x2,y2) =
                (ring_add r x1 x2,ring_add r y1 y2)) /\
            (!x1 y1 x2 y2.
                ring_sub(quadratic_ring r (p,q)) (x1,y1) (x2,y2) =
                (ring_sub r x1 x2,ring_sub r y1 y2)) /\
            (!x1 y1 x2 y2.
                ring_mul(quadratic_ring r (p,q)) (x1,y1) (x2,y2) =
                (ring_add r (ring_mul r x1 x2)
                            (ring_mul r q (ring_mul r y1 y2)),
                 ring_sub r (ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))
                            (ring_mul r p (ring_mul r y1 y2))))`,
  SIMP_TAC[QUADRATIC_RING; IN_CROSS; ring_sub] THEN REWRITE_TAC[ring_sub]);;

let RING_MONOMORPHISM_QUADRATIC_RING = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_monomorphism (r,quadratic_ring r (p,q)) (\x. (x,ring_0 r))`,
  SIMP_TAC[RING_MONOMORPHISM_ALT; RING_HOMOMORPHISM; QUADRATIC_RING_CLAUSES;
           SUBSET; FORALL_IN_IMAGE; PAIR_EQ; RING_0] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let RING_OF_NUM_QUADRATIC_RING = prove
 (`!(r:A ring) p q n.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_of_num (quadratic_ring r (p,q)) n =
            (ring_of_num r n,ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_of_num; QUADRATIC_RING_CLAUSES] THEN
  REWRITE_TAC[PAIR_EQ] THEN RING_TAC);;

let RING_CHAR_QUADRATIC_RING = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_char (quadratic_ring r (p,q)) = ring_char r`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_QUADRATIC_RING]);;

(* ------------------------------------------------------------------------- *)
(* Norm and conjugation, and the resulting domain and field criteria.        *)
(* ------------------------------------------------------------------------- *)

let quadratic_norm = define
 `quadratic_norm (r:A ring) (p:A,q:A) (x:A,y:A) =
    ring_sub r (ring_sub r (ring_pow r x 2) (ring_mul r p (ring_mul r x y)))
               (ring_mul r q (ring_pow r y 2))`;;

let quadratic_conj = define
 `quadratic_conj (r:A ring) (p:A,q:A) (x:A,y:A) =
        (ring_sub r x (ring_mul r p y),ring_neg r y)`;;

let QUADRATIC_NORM_IN_CARRIER = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_norm r (p,q) z IN ring_carrier r`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_norm] THEN
  REPEAT STRIP_TAC THEN RING_CARRIER_TAC);;

let QUADRATIC_NORM_MUL = prove
 (`!(r:A ring) p q z w.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q)) /\
        w IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_norm r (p,q) (ring_mul (quadratic_ring r (p,q)) z w) =
            ring_mul r (quadratic_norm r (p,q) z) (quadratic_norm r (p,q) w)`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_norm] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let QUADRATIC_CONJ_IN_CARRIER = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_conj r (p,q) z IN ring_carrier(quadratic_ring r (p,q))`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj] THEN
  REPEAT STRIP_TAC THEN RING_CARRIER_TAC);;

let QUADRATIC_MUL_CONJ = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> ring_mul (quadratic_ring r (p,q)) z (quadratic_conj r (p,q) z) =
            (quadratic_norm r (p,q) z,ring_0 r)`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj;
           quadratic_norm; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let QUADRATIC_CONJ_CONJ = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_conj r (p,q) (quadratic_conj r (p,q) z) = z`,
  REWRITE_TAC[IMP_CONJ; FORALL_PAIR_THM] THEN
  SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_AUTOMORPHISM_QUADRATIC_CONJ = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_automorphism (quadratic_ring r (p,q))
                              (quadratic_conj r (p,q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                 QUADRATIC_CONJ_IN_CARRIER] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; quadratic_conj; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    ASM_MESON_TAC[QUADRATIC_CONJ_CONJ; QUADRATIC_CONJ_IN_CARRIER];
    ASM_MESON_TAC[QUADRATIC_CONJ_CONJ]]);;

let INTEGRAL_DOMAIN_QUADRATIC_RING = prove
 (`!(r:A ring) p q.
        integral_domain r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
        (!z. z IN ring_carrier(quadratic_ring r (p,q)) /\
             quadratic_norm r (p,q) z = ring_0 r
             ==> z = ring_0(quadratic_ring r (p,q)))
        ==> integral_domain(quadratic_ring r (p,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[integral_domain] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    ASM_MESON_TAC[integral_domain];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:A#A`; `w:A#A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `q:A`; `z:A#A`; `w:A#A`]
        QUADRATIC_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_0 (quadratic_ring r (p,q)) = (ring_0 r:A,ring_0 r)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[quadratic_norm] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_sub r (ring_pow r (ring_0 r) 2)
                (ring_mul r p (ring_mul r (ring_0 r) (ring_0 r))))
               (ring_mul r q (ring_pow r (ring_0 r) 2)) = ring_0 (r:A ring)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM quadratic_norm] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; QUADRATIC_NORM_IN_CARRIER] THEN
  ASM_SMT_TAC[QUADRATIC_RING_CLAUSES]);;

let FIELD_QUADRATIC_RING = prove
 (`!(r:A ring) p q.
        field r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
        (!z. z IN ring_carrier(quadratic_ring r (p,q)) /\
             quadratic_norm r (p,q) z = ring_0 r
             ==> z = ring_0(quadratic_ring r (p,q)))
        ==> field(quadratic_ring r (p,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[field] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    ASM_MESON_TAC[field];
    ALL_TAC] THEN
  X_GEN_TAC `z:A#A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(quadratic_norm r (p,q) (z:A#A) = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (quadratic_ring r (p,q))
      (ring_inv r (quadratic_norm r (p,q) z),ring_0 r)
      (quadratic_conj r (p,q) (z:A#A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER; QUADRATIC_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RING_INV; RING_0; QUADRATIC_NORM_IN_CARRIER; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (quadratic_ring r (p,q)) (z:A#A)
      (ring_mul (quadratic_ring r (p,q))
        (ring_inv r (quadratic_norm r (p,q) z),ring_0 r)
        (quadratic_conj r (p,q) z)) =
    ring_mul (quadratic_ring r (p,q))
        (ring_inv r (quadratic_norm r (p,q) z),ring_0 r)
        (ring_mul (quadratic_ring r (p,q)) z (quadratic_conj r (p,q) z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (r:B ring) z (ring_mul r a c) =
      ring_mul r a (ring_mul r z c)`) THEN
    ASM_SIMP_TAC[QUADRATIC_CONJ_IN_CARRIER; QUADRATIC_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RING_INV; RING_0; QUADRATIC_NORM_IN_CARRIER; FIELD_UNIT];
    ASM_SIMP_TAC[QUADRATIC_MUL_CONJ; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
    SUBGOAL_THEN `quadratic_norm r (p,q) (z:A#A) IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[QUADRATIC_NORM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
      RING_ADD_LZERO; RING_SUB_RZERO; RING_MUL_LINV; FIELD_UNIT; RING_INV;
      RING_0; RING_1]]);;

let QUADRATIC_NORM_EQ_0_ROOT = prove
 (`!(r:A ring) p q x y.
        field r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        quadratic_norm r (p,q) (x,y) = ring_0 r /\ ~(y = ring_0 r)
        ==> let t = ring_neg r (ring_div r x y) in
            ring_add r (ring_pow r t 2) (ring_mul r p t) = q`,
  REWRITE_TAC[quadratic_norm] THEN REPEAT STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN FIELD_TAC);;

let FIELD_QUADRATIC_RING_ROOTFREE = prove
 (`!(r:A ring) p q.
        field r /\ p IN ring_carrier r /\ q IN ring_carrier r /\
        (!t. t IN ring_carrier r
             ==> ~(ring_add r (ring_pow r t 2) (ring_mul r p t) = q))
        ==> field(quadratic_ring r (p,q))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_QUADRATIC_RING THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:A = ring_0 r` THENL
   [UNDISCH_TAC `quadratic_norm r (p,q) (x:A,y) = ring_0 r` THEN
    ASM_REWRITE_TAC[quadratic_norm] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_RULE
     `integral_domain (r:A ring)
      ==> (ring_sub r (ring_sub r (ring_pow r x 2)
             (ring_mul r p (ring_mul r x (ring_0 r))))
             (ring_mul r q (ring_pow r (ring_0 r) 2)) = ring_0 r <=>
           x = ring_0 r)`];
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `q:A`; `x:A`; `y:A`]
      QUADRATIC_NORM_EQ_0_ROOT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_neg r (ring_div r x y):A`) THEN
    ASM_SIMP_TAC[RING_NEG; RING_DIV; FIELD_UNIT]]);;

(* ------------------------------------------------------------------------- *)
(* Determinants of size 2 and 3 by Laplace expansion.                        *)
(* ------------------------------------------------------------------------- *)

let RING_DET_LT_2 = prove
 (`!(r:A ring) (f:num->num->A).
        f 0 0 IN ring_carrier r /\ f 0 1 IN ring_carrier r /\
        f 1 0 IN ring_carrier r /\ f 1 1 IN ring_carrier r
        ==> ring_det r {i | i < 2} f =
            ring_sub r (ring_mul r (f 0 0) (f 1 1))
                       (ring_mul r (f 0 1) (f 1 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < 2} = {0,1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ASM_SIMP_TAC[RING_DET_PAIR; ARITH_EQ]]);;

let RING_DET_LT_3 = prove
 (`!(r:A ring) (f:num->num->A).
        (!i j. i < 3 /\ j < 3 ==> f i j IN ring_carrier r)
        ==> ring_det r {i | i < 3} f =
            ring_add r
             (ring_sub r
               (ring_mul r (f 0 0)
                 (ring_sub r (ring_mul r (f 1 1) (f 2 2))
                             (ring_mul r (f 1 2) (f 2 1))))
               (ring_mul r (f 0 1)
                 (ring_sub r (ring_mul r (f 1 0) (f 2 2))
                             (ring_mul r (f 1 2) (f 2 0)))))
             (ring_mul r (f 0 2)
               (ring_sub r (ring_mul r (f 1 0) (f 2 1))
                           (ring_mul r (f 1 1) (f 2 0))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < 3} = 0 INSERT {1,2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:num->num->A) 0 0 IN ring_carrier r /\ f 0 1 IN ring_carrier r /\
    f 0 2 IN ring_carrier r /\ f 1 0 IN ring_carrier r /\
    f 1 1 IN ring_carrier r /\ f 1 2 IN ring_carrier r /\
    f 2 0 IN ring_carrier r /\ f 2 1 IN ring_carrier r /\
    f 2 2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_LAPLACE_INSERT o
    lhand o snd) THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
              ARITH_EQ] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!b. b = 0 \/ b = 1 \/ b = 2
        ==> ring_mul r ((f:num->num->A) 0 b)
             (ring_mul r (ring_sign r (swap(0,b)))
               (ring_det r {1,2} (\i j. f i (swap(0,b) j)))) IN
            ring_carrier r`
  (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN
             MP_TAC(SPEC `2` th)) THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_SIGN; RING_DET];
    REWRITE_TAC[ARITH_EQ] THEN REPEAT DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[RING_SIGN_SWAP; ARITH_EQ] THEN
  REWRITE_TAC[swap; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_DET_PAIR; ARITH_EQ] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The free basis 1, Y of quadratic_ring r (p,q) over r and the norm as the  *)
(* determinant of multiplication in it (algebra_norm, Library/ring_det.ml).  *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RING_BASIS_SUM = prove
 (`!(r:A ring) p q c.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        c 0 IN ring_carrier r /\ c 1 IN ring_carrier r
        ==> ring_sum (quadratic_ring r (p,q)) {i | i < 2}
             (\i. ring_mul (quadratic_ring r (p,q)) (c i,ring_0 r)
                    (if i = 0 then (ring_1 r,ring_0 r)
                     else (ring_0 r,ring_1 r))) = (c 0,c 1)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL; QUADRATIC_RING_CLAUSES; RING_0; RING_1;
               RING_ADD; RING_SUB; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THEN RING_TAC);;

let QUADRATIC_RING_FREE_BASIS = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> free_basis (r,quadratic_ring r (p,q)) (\x. x,ring_0 r) 2
              (\i. if i = 0 then (ring_1 r,ring_0 r)
                   else (ring_0 r,ring_1 r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_basis; FORALL_LT_2; ARITH_EQ] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `\i. if i = 0 then x:A else y` THEN
    ASM_SIMP_TAC[ARITH_EQ; QUADRATIC_RING_BASIS_SUM];
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `q:A`; `c:num->A`]
      QUADRATIC_RING_BASIS_SUM) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]]);;

let QUADRATIC_NORM_ALGEBRA_NORM = prove
 (`!(r:A ring) p q z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        z IN ring_carrier(quadratic_ring r (p,q))
        ==> quadratic_norm r (p,q) z =
            algebra_norm (r,quadratic_ring r (p,q)) (\x. x,ring_0 r) z`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `z:A#A` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST1_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ y IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[QUADRATIC_RING_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. x,ring_0 (r:A ring)`; `r:A ring`;
                 `quadratic_ring (r:A ring) (p,q)`; `2`;
                 `\i. if i = 0 then (ring_1 r,ring_0 r)
                      else (ring_0 r,ring_1 (r:A ring))`;
                 `(x,y):A#A`] ALGEBRA_NORM_FREE_BASIS) THEN
  ASM_SIMP_TAC[QUADRATIC_RING_FREE_BASIS; RING_MONOMORPHISM_QUADRATIC_RING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier r /\ v IN ring_carrier r
          ==> basis_coordinates (r,quadratic_ring r (p,q)) (\x. x,ring_0 r) 2
                (\i. if i = 0 then ring_1 r,ring_0 r else ring_0 r,ring_1 r)
                (u,v) 0 = u /\
              basis_coordinates (r,quadratic_ring r (p,q)) (\x. x,ring_0 r) 2
                (\i. if i = 0 then ring_1 r,ring_0 r else ring_0 r,ring_1 r)
                (u,v) 1 = v:A`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:A. x,ring_0 (r:A ring)`; `r:A ring`;
                   `quadratic_ring (r:A ring) (p,q)`; `2`;
                   `\i. if i = 0 then (ring_1 r,ring_0 r)
                        else (ring_0 r,ring_1 (r:A ring))`;
                   `(u,v):A#A`; `\i. if i = 0 then u else v:A`]
      BASIS_COORDINATES_UNIQUE) THEN
    ASM_SIMP_TAC[QUADRATIC_RING_FREE_BASIS; RING_MONOMORPHISM_QUADRATIC_RING;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM; FORALL_LT_2; ARITH_EQ;
                 QUADRATIC_RING_BASIS_SUM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_LT_2 o rand o snd) THEN
  ASM_SIMP_TAC[MUL_MATRIX_IN_CARRIER; QUADRATIC_RING_FREE_BASIS; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[mul_matrix; ARITH_EQ] THEN
  SUBGOAL_THEN
   `ring_mul (quadratic_ring (r:A ring) (p,q)) (x,y) (ring_1 r,ring_0 r) =
    (x,y) /\
    ring_mul (quadratic_ring r (p,q)) (x,y) (ring_0 r,ring_1 r) =
    (ring_mul r q y,ring_sub r x (ring_mul r p y))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ; RING_0; RING_1] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r q y IN ring_carrier r /\
    ring_sub r x (ring_mul r p y) IN ring_carrier (r:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[quadratic_norm] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Products of ideals: ideal_prod of ANT/ideal_arith.ml on generating sets.  *)
(* The group law below works with the ideal classes of                       *)
(* ANT/dedekind_struct.ml (k IN ideal_class r j).                            *)
(* ------------------------------------------------------------------------- *)

let IDEAL_PROD_SUBSET_CARRIER = prove
 (`!r s t:A->bool. ideal_prod r s t SUBSET ring_carrier r`,
  REWRITE_TAC[ideal_prod; IDEAL_GENERATED_SUBSET]);;

let IDEAL_PROD_IDEAL_GENERATED_LEFT = prove
 (`!r s t:A->bool.
        s SUBSET ring_carrier r /\ t SUBSET ring_carrier r
        ==> ideal_prod r (ideal_generated r s) t = ideal_prod r s t`,
  MESON_TAC[IDEAL_PROD_IDEAL_GENERATED; IDEAL_GENERATED_BY_IDEAL_GENERATED;
            IDEAL_GENERATED_SUBSET]);;

let IDEAL_PROD_IDEAL_GENERATED_RIGHT = prove
 (`!r s t:A->bool.
        s SUBSET ring_carrier r /\ t SUBSET ring_carrier r
        ==> ideal_prod r s (ideal_generated r t) = ideal_prod r s t`,
  MESON_TAC[IDEAL_PROD_IDEAL_GENERATED; IDEAL_GENERATED_BY_IDEAL_GENERATED;
            IDEAL_GENERATED_SUBSET]);;

let IDEAL_PROD_SING_SING = prove
 (`!r a b s:A->bool.
        a IN ring_carrier r /\ b IN ring_carrier r /\ s SUBSET ring_carrier r
        ==> ideal_prod r {a} (ideal_prod r {b} s) =
            ideal_prod r {ring_mul r a b} s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IDEAL_PROD_ASSOC; SING_SUBSET] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ideal_prod] THEN
  ASM_SIMP_TAC[RING_SETMUL_SING; IDEAL_PROD_IDEAL_GENERATED_LEFT;
               SING_SUBSET; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Abstract transfer principle: if an operation on a set maps into ideal     *)
(* classes multiplicatively, with only the base point mapping to the class   *)
(* of the whole ring, then the map is injective and the operation is         *)
(* associative. This is the key to the group law for elliptic curves.        *)
(* ------------------------------------------------------------------------- *)

let IDEAL_CLASS_TRANSFER = prove
 (`!(r:A ring) (s:B->bool) z neg add (cl:B->A->bool).
        integral_domain r /\
        z IN s /\ (!x. x IN s ==> neg x IN s) /\
        (!x y. x IN s /\ y IN s ==> add x y IN s) /\
        (!x. x IN s ==> ring_ideal r (cl x) /\ ~(cl x = {ring_0 r})) /\
        cl z = ring_carrier r /\
        (!x y. x IN s /\ y IN s
               ==> ideal_prod r (cl x) (cl y) IN
                   ideal_class r (cl(add x y))) /\
        (!x. x IN s /\ ring_carrier r IN ideal_class r (cl x) ==> x = z) /\
        (!x. x IN s ==> add x (neg x) = z) /\
        (!x y. x IN s /\ y IN s /\ add x (neg y) = z ==> x = y)
        ==> (!x y. x IN s /\ y IN s /\ cl y IN ideal_class r (cl x)
                   ==> x = y) /\
            (!x y w. x IN s /\ y IN s /\ w IN s
                     ==> add x (add y w) = add (add x y) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> (cl:B->A->bool) x SUBSET ring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (cl:B->A->bool) x IN ideal_class r (cl x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IDEAL_CLASS_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IDEAL_CLASS_TRANS THEN
    EXISTS_TAC `ideal_prod r ((cl:B->A->bool) y) (cl((neg:B->B) y))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_CLASS_TRANS THEN
      EXISTS_TAC `ideal_prod r ((cl:B->A->bool) x) (cl((neg:B->B) y))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_CLASS_MUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IDEAL_CLASS_SYM THEN
      SUBGOAL_THEN
       `ring_carrier r = (cl:B->A->bool) ((add:B->B->B) y ((neg:B->B) y))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `w:B`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IDEAL_CLASS_TRANS THEN
    EXISTS_TAC `ideal_prod r ((cl:B->A->bool) x) (cl((add:B->B->B) y w))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_CLASS_TRANS THEN
    EXISTS_TAC `ideal_prod r (ideal_prod r ((cl:B->A->bool) x) (cl y))
                             (cl(w:B))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM IDEAL_PROD_ASSOC] THEN
      MATCH_MP_TAC IDEAL_CLASS_MUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IDEAL_CLASS_TRANS THEN
      EXISTS_TAC `ideal_prod r ((cl:B->A->bool) ((add:B->B->B) x y))
                               (cl(w:B))` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IDEAL_CLASS_SYM THENL
       [MATCH_MP_TAC IDEAL_CLASS_MUL THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* A few generic tactics and field facts.                                    *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_TAC =
  REPEAT GEN_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  W(fun (asl,w) ->
        let th = INTEGRAL_DOMAIN_RULE w in
        (MATCH_ACCEPT_TAC th ORELSE
         ((fun g -> MATCH_MP_TAC th g) THEN ASM_REWRITE_TAC[])));;

let SPLIT_ASSUM_TAC =
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

let FIELD_DIV_RMUL = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f (ring_div f a b) b = a`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_DIV_LMUL = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f b (ring_div f a b) = a`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_DIV_EQ_RMUL = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f)
        ==> (ring_div f x y = z <=> x = ring_mul f z y)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_DIV_UNIQUE = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f) /\ ring_mul f z y = x
        ==> ring_div f x y = z`,
  SIMP_TAC[FIELD_DIV_EQ_RMUL]);;

let FIELD_DIV_EQ_DIV = prove
 (`!f x y x' y':A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(y = ring_0 f) /\ ~(y' = ring_0 f)
        ==> (ring_div f x y = ring_div f x' y' <=>
             ring_mul f x y' = ring_mul f x' y)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let GEN_RING_RULE =
  let is_ringty ty =
    match ty with Tyapp("ring",[_]) -> true | _ -> false in
  fun tm ->
    let rtms = setify Term.(<=)
     (find_terms (fun t -> is_ringty(type_of t) && not(is_var t)) tm) in
    let maximal = filter
     (fun t -> not(exists (fun u -> u <> t && free_in t u) rtms)) rtms in
    let vs = map (fun t -> genvar(type_of t)) maximal in
    let th = RING_RULE(subst (zip vs maximal) tm) in
    INST (zip maximal vs) th;;

let GEN_RING_TAC =
  REPEAT GEN_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  W(fun (asl,w) ->
        let th = GEN_RING_RULE w in
        (MATCH_ACCEPT_TAC th ORELSE
         ((fun g -> MATCH_MP_TAC th g) THEN ASM_REWRITE_TAC[])));;

let POLY_0_1_IN_RING = prove
 (`!r:A ring s:V->bool.
        poly_0 r IN ring_carrier(poly_ring r s) /\
        poly_1 r IN ring_carrier(poly_ring r s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM(SPECL [`r:A ring`; `s:V->bool`]
               (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)));
              GSYM(SPECL [`r:A ring`; `s:V->bool`]
               (CONJUNCT1(CONJUNCT2(CONJUNCT2 POLY_RING_CLAUSES))))] THEN
  REWRITE_TAC[RING_0; RING_1]);;

let QUADRATIC_RING_ROOT = prove
 (`!(r:A ring) p q.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_add (quadratic_ring r (p,q))
             (ring_pow (quadratic_ring r (p,q)) (ring_0 r,ring_1 r) 2)
             (ring_mul (quadratic_ring r (p,q)) (p,ring_0 r)
                       (ring_0 r,ring_1 r)) =
            (q,ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ring_0 r:A,ring_1 r) IN ring_carrier(quadratic_ring r (p,q))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  CONJ_TAC THEN RING_TAC);;

let QUADRATIC_RING_DECOMPOSE = prove
 (`!(r:A ring) p q x y.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> (x,y) = ring_add (quadratic_ring r (p,q)) (x,ring_0 r)
                     (ring_mul (quadratic_ring r (p,q)) (y,ring_0 r)
                                                        (ring_0 r,ring_1 r))`,
  SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Some simple facts about univariate polynomials and their degrees.         *)
(* ------------------------------------------------------------------------- *)

let IN_POLY_RING_UNIV = prove
 (`!(r:A ring) p:(V->num)->A.
        p IN ring_carrier(poly_ring r (:V)) <=> ring_polynomial r p`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let POLY_DEG_VAR_RING_POW = prove
 (`!(r:A ring) (s:V->bool) i k.
        poly_deg r (ring_pow (poly_ring r s) (poly_var r i) k) =
        if ring_1 r = ring_0 r then 0 else k`,
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_VAR_POW]);;

let POLY_DEG_CMUL_VAR_POW_LE = prove
 (`!(f:A ring) c k.
        c IN ring_carrier f
        ==> ring_polynomial f (poly_mul f (poly_const f c)
                                (poly_pow f (poly_var f (one:1)) k)) /\
            poly_deg f (poly_mul f (poly_const f c)
                         (poly_pow f (poly_var f (one:1)) k)) <= k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `poly_deg f (poly_const f (c:A):(1->num)->A) +
              poly_deg f (poly_pow f (poly_var f (one:1)) k)` THEN
  ASM_SIMP_TAC[POLY_DEG_MUL_LE; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW] THEN
  REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR_POW] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let POLY_DEG_ADD_LE_GEN = prove
 (`!(r:A ring) (p:(V->num)->A) q m n.
        ring_polynomial r p /\ ring_polynomial r q /\
        poly_deg r p <= m /\ poly_deg r q <= n
        ==> ring_polynomial r (poly_add r p q) /\
            poly_deg r (poly_add r p q) <= MAX m n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POLYNOMIAL_ADD] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `MAX (poly_deg r (p:(V->num)->A))
                  (poly_deg r (q:(V->num)->A))` THEN
  ASM_SIMP_TAC[POLY_DEG_ADD_LE] THEN ASM_ARITH_TAC);;

let POLY_POW_EQ_0 = prove
 (`!(r:A ring) (p:(V->num)->A) n.
        integral_domain r /\ ring_polynomial r p
        ==> (poly_pow r p n = poly_0 r <=> p = poly_0 r /\ ~(n = 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `p:(V->num)->A`; `n:num`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; IN_POLY_RING_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let POLY_MUL_EQ_0 = prove
 (`!(r:A ring) (p:(V->num)->A) q.
        integral_domain r /\ ring_polynomial r p /\ ring_polynomial r q
        ==> (poly_mul r p q = poly_0 r <=> p = poly_0 r \/ q = poly_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `p:(V->num)->A`; `q:(V->num)->A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; IN_POLY_RING_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let QUADRATIC_NORM_SCALAR = prove
 (`!(r:A ring) p q a.
        p IN ring_carrier r /\ q IN ring_carrier r /\ a IN ring_carrier r
        ==> quadratic_norm r (p,q) (a,ring_0 r) = ring_pow r a 2`,
  REWRITE_TAC[quadratic_norm] THEN RING_TAC);;

let RING_SUBTERMS_CARRIER_TAC : tactic =
  fun (asl,w as g) ->
    let is_ringop t =
      match strip_comb t with
        (Const(("ring_add"|"ring_sub"|"ring_mul"|"ring_pow"),_),[_;_;_]) ->
          true
      | (Const("ring_neg",_),[_;_]) -> true
      | _ -> false in
    let tms = setify Term.(<=) (find_terms is_ringop w) in
    let mk_mem t =
      let r = hd(snd(strip_comb t)) in
      let ty = type_of t in
      mk_comb(mk_comb(mk_const("IN",[ty,aty]),t),
              mk_comb(mk_const("ring_carrier",[ty,aty]),r)) in
    MAP_EVERY (fun t -> TRY(SUBGOAL_THEN (mk_mem t) ASSUME_TAC THENL
                              [RING_CARRIER_TAC THEN NO_TAC; ALL_TAC]))
              tms g;;

let PURE_GEN_RING_TAC =
  W(fun (asl,w) ->
        let th = GEN_RING_RULE w in
        (MATCH_ACCEPT_TAC th ORELSE
         ((fun g -> MATCH_MP_TAC th g) THEN ASM_REWRITE_TAC[])));;

let POLY_DEG_DIVIDES_SQUARE_LINEAR = prove
 (`!(r:A ring) (p:(1->num)->A) q w.
        integral_domain r /\ ring_polynomial r p /\ ring_polynomial r q /\
        ring_polynomial r w /\ poly_deg r w = 1 /\
        poly_mul r p q = poly_pow r w 2
        ==> poly_deg r p <= 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w:(1->num)->A = poly_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_deg r (w:(1->num)->A) = 1` THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:(1->num)->A = poly_0 r) /\ ~(q:(1->num)->A = poly_0 r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:(1->num)->A`; `2`] POLY_POW_EQ_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`; `q:(1->num)->A`]
      POLY_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`; `q:(1->num)->A`]
    POLY_DEG_MUL) THEN
  ASM_SIMP_TAC[POLY_DEG_POW] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tools for proving equalities of explicitly generated ideals: generators   *)
(* of products, membership by explicit linear combinations, transfer of      *)
(* equations along monomorphisms and certificate-based ring reasoning.       *)
(* ------------------------------------------------------------------------- *)

let IDEAL_GENERATED_EQ_GENERATORS = prove
 (`!r s t:A->bool.
        s SUBSET ring_carrier r /\ t SUBSET ring_carrier r /\
        s SUBSET ideal_generated r t /\ t SUBSET ideal_generated r s
        ==> ideal_generated r s = ideal_generated r t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]);;

let IN_IDEAL_GENERATED_ADD = prove
 (`!r s x y:A.
        x IN ideal_generated r s /\ y IN ideal_generated r s
        ==> ring_add r x y IN ideal_generated r s`,
  MESON_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_GENERATED]);;

let IN_IDEAL_GENERATED_LMUL_INC = prove
 (`!r s c g:A.
        c IN ring_carrier r /\ g IN ring_carrier r /\ g IN s
        ==> ring_mul r c g IN ideal_generated r s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`] IDEAL_GENERATED_SUBSET_CARRIER) THEN
  ASM SET_TAC[]);;

let RING_SETMUL_INSERT = prove
 (`!r a s t:A->bool.
        ring_setmul r (a INSERT s) t =
        IMAGE (ring_mul r a) t UNION ring_setmul r s t`,
  REWRITE_TAC[ring_setmul; EXTENSION; IN_UNION; IN_IMAGE; IN_INSERT;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RING_SETMUL_EMPTY = prove
 (`!r t:A->bool. ring_setmul r {} t = {}`,
  REWRITE_TAC[ring_setmul; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM]);;

let IDEAL_PROD_SING_GENERATED = prove
 (`!r a t:A->bool.
        a IN ring_carrier r /\ t SUBSET ring_carrier r
        ==> ideal_prod r {a} (ideal_generated r t) =
            ideal_generated r (IMAGE (ring_mul r a) t)`,
  SIMP_TAC[IDEAL_PROD_IDEAL_GENERATED_RIGHT; SING_SUBSET] THEN
  REWRITE_TAC[ideal_prod; RING_SCALE_SETMUL]);;

let IDEAL_COMB_TAC (cs:term list) (idtac:tactic) : tactic =
  fun (asl,w as g) ->
    let z = lhand w and idl = rand w in
    let r = lhand idl and s = rand idl in
    let gens = dest_setenum s in
    if length cs <> length gens then failwith "IDEAL_COMB_TAC: length" else
    let add = mk_icomb(mk_const("ring_add",[]),r)
    and mul = mk_icomb(mk_const("ring_mul",[]),r) in
    let terms = map2 (fun c t -> mk_comb(mk_comb(mul,c),t)) cs gens in
    let sumtm = end_itlist (fun a b -> mk_comb(mk_comb(add,a),b)) terms in
    (SUBGOAL_THEN (mk_eq(z,sumtm))
      (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
      [idtac;
       REPEAT(MATCH_MP_TAC IN_IDEAL_GENERATED_ADD THEN CONJ_TAC) THEN
       MATCH_MP_TAC IN_IDEAL_GENERATED_LMUL_INC THEN
       REWRITE_TAC[IN_INSERT] THEN
       REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC]) g;;

let RING_TAC_ON (ty:hol_type) : tactic =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (fun th -> is_eq(concl th) && type_of(lhs(concl th)) = ty))) THEN
  PURE_GEN_RING_TAC;;

let TRANSFER_TAC (mono:term) (tm:term) : tactic =
  fun (asl,w as g) ->
    let th = RING_MONOMORPHIC_IMAGE_RULE (ASSUME mono) tm in
    MP_TAC(EQ_MP th (ASSUME tm)) g;;

let MEMBERSHIP_SIMP_TAC (thms:thm list) : tactic =
  fun (asl,w as g) ->
    let mems = filter (fun th -> can (term_match [] `(x:B) IN s`) (concl th))
                      (map snd asl) in
    SIMP_TAC (mems @ thms) g;;

let RING_CERT2 = prove
 (`!r z s c1 a1 b1 c2 a2 b2:A.
        z IN ring_carrier r /\ s IN ring_carrier r /\
        c1 IN ring_carrier r /\ a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
        c2 IN ring_carrier r /\ a2 IN ring_carrier r /\ b2 IN ring_carrier r /\
        ring_sub r z s =
        ring_add r (ring_mul r c1 (ring_sub r a1 b1))
                   (ring_mul r c2 (ring_sub r a2 b2)) /\
        a1 = b1 /\ a2 = b2
        ==> z = s`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pushing a ring homomorphism through a ring expression. Given a theorem    *)
(* |- ring_homomorphism(r,r') f and a ring expression tm in r, the rule      *)
(* returns asms |- f tm = tm', where tm' is the corresponding expression in  *)
(* r' with each atom x replaced by f x, and asms are x IN ring_carrier r.    *)
(* RING_HOMOMORPHISM_IMAGE_TAC proves goals f tm = tm'' by this followed by  *)
(* REFL or RING_TAC, discharging the membership assumptions by the          *)
(* assumption list (or RING_CARRIER_TAC).                                   *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_IMAGE_RULE =
  let pth = prove
   (`!r r' (f:A->B).
          ring_homomorphism(r,r') f
          ==> (!x. x IN ring_carrier r
                   ==> x IN ring_carrier r /\ f x = f x) /\
              (ring_0 r IN ring_carrier r /\ f(ring_0 r) = ring_0 r') /\
              (ring_1 r IN ring_carrier r /\ f(ring_1 r) = ring_1 r') /\
              (!n. ring_of_num r n IN ring_carrier r /\
                   f(ring_of_num r n) = ring_of_num r' n) /\
              (!x x'. x IN ring_carrier r /\ f x = x'
                      ==> ring_neg r x IN ring_carrier r /\
                          f(ring_neg r x) = ring_neg r' x') /\
              (!n x x'.
                  x IN ring_carrier r /\ f x = x'
                  ==> ring_pow r x n IN ring_carrier r /\
                      f(ring_pow r x n) = ring_pow r' x' n) /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_add r x y IN ring_carrier r /\
                      f(ring_add r x y) = ring_add r' x' y') /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_sub r x y IN ring_carrier r /\
                      f(ring_sub r x y) = ring_sub r' x' y') /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_mul r x y IN ring_carrier r /\
                      f(ring_mul r x y) = ring_mul r' x' y')`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_0; RING_1; RING_OF_NUM; RING_NEG;
                  RING_POW; RING_ADD; RING_SUB; RING_MUL;
                  RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
                  RING_HOMOMORPHISM_RING_OF_NUM;
                  RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW;
                  RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
                  RING_HOMOMORPHISM_MUL]) in
  fun hth ->
    let [pth_asm; pth_0; pth_1; pth_num; pth_neg; pth_pow;
         pth_add; pth_sub],pth_mul =
      splitlist CONJ_PAIR (MATCH_MP pth hth) in
    let rec mterm tm =
      match tm with
        Comb(Const("ring_0",_),_) -> pth_0
      | Comb(Const("ring_1",_),_) -> pth_1
      | Comb(Comb(Const("ring_of_num",_),_),n) -> SPEC n pth_num
      | Comb(Comb(Const("ring_neg",_),_),s) ->
          MATCH_MP pth_neg (mterm s)
      | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
          MATCH_MP (SPEC n pth_pow) (mterm s)
      | Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
          MATCH_MP pth_add (CONJ (mterm s) (mterm t))
      | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
          MATCH_MP pth_sub (CONJ (mterm s) (mterm t))
      | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
          MATCH_MP pth_mul (CONJ (mterm s) (mterm t))
      | _ -> UNDISCH(SPEC tm pth_asm) in
    fun tm -> CONJUNCT2(mterm tm);;

let RING_HOMOMORPHISM_IMAGE_TAC (hth:thm) (ths:thm list) : tactic =
  fun (asl,w as g) ->
    let l,r = dest_eq w in
    let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand l) in
    let tm' = rand(concl th) in
    (TRANS_TAC EQ_TRANS tm' THEN CONJ_TAC THENL
      [MP_TAC(itlist DISCH (hyp th) th) THEN
       REPEAT(ANTS_TAC THENL
        [ASM_SIMP_TAC ths ORELSE RING_CARRIER_TAC; ALL_TAC]) THEN
       DISCH_THEN ACCEPT_TAC;
       REFL_TAC ORELSE RING_TAC]) g;;

let RING_HOMOMORPHISM_IMAGE_CONV (hth:thm) : conv =
  let hf = rand(concl hth) in
  fun t ->
    match t with
      Comb(h,u) when h = hf && not(is_var u) ->
        let eq = RING_HOMOMORPHISM_IMAGE_RULE hth u in
        if rand(concl eq) = t then failwith "RING_HOMOMORPHISM_IMAGE_CONV"
        else eq
    | _ -> failwith "RING_HOMOMORPHISM_IMAGE_CONV";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_algebra_iface;;
type_invention_error := ellport_algebra_tie;;
