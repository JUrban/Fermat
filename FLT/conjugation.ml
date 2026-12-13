(* ========================================================================= *)
(* Involutions of algebraically closed fields of characteristic 0. No new    *)
(* constants. An automorphism c of an algebraically closed field k of        *)
(* characteristic 0 with c c = 1 and c <> 1 sends every root of unity z to 1 *)
(* / z (RING_AUTOMORPHISM_INVOLUTION_ROOT_OF_UNITY); so does every such c in *)
(* a Galois group galois_group(k,l) h, over any base                         *)
(* (GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY).                                  *)
(*                                                                           *)
(* Route, elementary and without Artin's theorem: for an involutive c, with  *)
(* 2 <> 0 and e nonzero with c e = -e, every x is u + v e with u, v fixed,   *)
(* uniquely (RING_INVOLUTION_ANTIFIXED_DECOMPOSITION). With d = y - c y for  *)
(* a y not fixed by c and a square root u + v d of d, i = d v / u is         *)
(* anti-fixed with i^2 = -1. In the fixed field -1 is not a square, and x^2  *)
(* + y^2 is the square of p^2 + q^2 for a square root p + q i of x + y i. So *)
(* for a nonzero fixed square N there are fixed nonzero s_m with (N - 1)     *)
(* s_m^2 = N^m - 1, and N^n = 1 forces N = 1; apply this to N = z c(z) = x^2 *)
(* + y^2 for z = x + y i.                                                    *)
(*                                                                           *)
(* Uses: Library/galois.ml (GALOIS_GROUP) and Library/fieldtheory.ml         *)
(* (ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT, FIELD_TAC).                         *)
(* ========================================================================= *)

needs "Library/galois.ml";;

(* ------------------------------------------------------------------------- *)
(* Involutions: the decomposition along an anti-fixed element, and roots of  *)
(* unity under an involution of an algebraically closed field of             *)
(* characteristic 0.                                                         *)
(* ------------------------------------------------------------------------- *)

(* An involutive endomorphism c of a field of characteristic other than 2,
   and e nonzero with c e = -e: every x is u + v e with u, v fixed by c,
   namely u = (x + c x) / 2 and v = (x - c x) / (2 e), and the
   decomposition is unique (apply c to a relation and add). *)

let RING_INVOLUTION_ANTIFIXED_DECOMPOSITION = prove
 (`!k (c:A->A) e.
        field k /\ ~(ring_char k divides 2) /\ ring_homomorphism(k,k) c /\
        (!x. x IN ring_carrier k ==> c(c x) = x) /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\ c e = ring_neg k e
        ==> (!x. x IN ring_carrier k
                 ==> ?u v. u IN ring_carrier k /\ c u = u /\
                           v IN ring_carrier k /\ c v = v /\
                           x = ring_add k u (ring_mul k v e)) /\
            (!u v u' v'.
                 u IN ring_carrier k /\ c u = u /\
                 v IN ring_carrier k /\ c v = v /\
                 u' IN ring_carrier k /\ c u' = u' /\
                 v' IN ring_carrier k /\ c v' = v' /\
                 ring_add k u (ring_mul k v e) = ring_add k u' (ring_mul k v' e)
                 ==> u = u' /\ v = v')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier k ==> c x IN ring_carrier k) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_add k x y) = ring_add k (c x) (c y)) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_sub k x y) = ring_sub k (c x) (c y)) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_mul k x y) = ring_mul k (c x) (c y)) /\
    (!x:A. x IN ring_carrier k ==> c(ring_inv k x) = ring_inv k (c x)) /\
    (c:A->A)(ring_1 k) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_ADD;
                  RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
                  FIELD_HOMOMORPHISM_INV; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k) (ring_1 k) IN ring_carrier k /\
    ring_mul k (ring_add k (ring_1 k) (ring_1 k)) e IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k (ring_add k x ((c:A->A) x))
                  (ring_inv k (ring_add k (ring_1 k) (ring_1 k)))`;
      `ring_mul k (ring_sub k x ((c:A->A) x))
                  (ring_inv k (ring_mul k (ring_add k (ring_1 k) (ring_1 k))
                                          e))`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_SUB; RING_INV; RING_1] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f x y t:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                     t IN ring_carrier f
                     ==> ring_mul f (ring_add f y x) t =
                         ring_mul f (ring_add f x y) t`,
        FIELD_TAC))) THEN
      ASM_SIMP_TAC[RING_INV];
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f x y e:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                     e IN ring_carrier f /\
                     ~(ring_char f divides 2) /\
                     ~(e = ring_0 f)
                     ==> ring_mul f (ring_sub f y x)
                          (ring_inv f (ring_mul f
                            (ring_add f (ring_1 f) (ring_1 f))
                            (ring_neg f e))) =
                         ring_mul f (ring_sub f x y)
                          (ring_inv f (ring_mul f
                            (ring_add f (ring_1 f) (ring_1 f)) e))`,
        REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f x y e:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                     e IN ring_carrier f /\
                     ~(ring_char f divides 2) /\
                     ~(e = ring_0 f)
                     ==> x = ring_add f
                              (ring_mul f (ring_add f x y)
                                (ring_inv f (ring_add f (ring_1 f) (ring_1 f))))
                              (ring_mul f
                                (ring_mul f (ring_sub f x y)
                                  (ring_inv f (ring_mul f
                                    (ring_add f (ring_1 f) (ring_1 f)) e)))
                                e)`,
        REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
      ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `c:A->A` o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_add"))
          (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `v:A`; `u':A`; `v':A`; `e:A`]
     (prove
      (`!f u v u' v' e:A.
          field f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
          u' IN ring_carrier f /\ v' IN ring_carrier f /\
          e IN ring_carrier f /\ ~(e = ring_0 f) /\
          ~(ring_char f divides 2)
          ==> ring_add f u (ring_mul f v e) = ring_add f u' (ring_mul f v' e)
              ==> ring_add f u (ring_mul f v (ring_neg f e)) =
                  ring_add f u' (ring_mul f v' (ring_neg f e))
                  ==> u = u' /\ v = v'`,
       REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* An automorphism c of an algebraically closed field of characteristic 0
   with c c = 1 and c <> 1 sends every root of unity z to 1 / z. With d =
   y - c y for a y not fixed by c, every element is u + v d with u, v
   fixed (RING_INVOLUTION_ANTIFIXED_DECOMPOSITION); a square root s = u +
   v d of d gives u^2 + v^2 d^2 = 0 and 2 u v = 1, so i = d v / u is
   anti-fixed with i^2 = -1. In the fixed field, -1 is not a square (a
   square root of -1 there would be +-i), and a sum x^2 + y^2 is the
   square (p^2 + q^2)^2 for a square root p + q i of x + y i, nonzero
   unless y = 0 (otherwise (x / y)^2 = -1). So for a nonzero fixed square
   N, (N - 1) s_m^2 = N^m - 1 with s_m fixed and nonzero (s_(m+1)^2 =
   s_m^2 + (w^m)^2 where N = w^2), and N^n = 1 forces N = 1. Apply this to
   N = z c(z) = x^2 + y^2 for z = x + y i. *)

let RING_AUTOMORPHISM_INVOLUTION_ROOT_OF_UNITY = prove
 (`!k (c:A->A) z n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_automorphism k c /\
        (!x. x IN ring_carrier k ==> c(c x) = x) /\
        (?x. x IN ring_carrier k /\ ~(c x = x)) /\
        z IN ring_carrier k /\ ~(n = 0) /\ ring_pow k z n = ring_1 k
        ==> c z = ring_inv k z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (c:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* 2 is invertible *)
  SUBGOAL_THEN `~(ring_char (k:A ring) divides 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* c commutes with the operations *)
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier k ==> c x IN ring_carrier k) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_add k x y) = ring_add k (c x) (c y)) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_sub k x y) = ring_sub k (c x) (c y)) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
             ==> c(ring_mul k x y) = ring_mul k (c x) (c y)) /\
    (!x:A. x IN ring_carrier k ==> c(ring_neg k x) = ring_neg k (c x)) /\
    (!x:A. x IN ring_carrier k ==> c(ring_inv k x) = ring_inv k (c x)) /\
    (!x:A m. x IN ring_carrier k ==> c(ring_pow k x m) = ring_pow k (c x) m) /\
    c(ring_0 k) = ring_0 k /\ c(ring_1 k) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_ADD;
                  RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
                  RING_HOMOMORPHISM_NEG; FIELD_HOMOMORPHISM_INV;
                  RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  (* squares equal: x = y or x = -y *)
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\
            ring_mul k x x = ring_mul k y y
            ==> x = y \/ x = ring_neg k y`
  (LABEL_TAC "sqeq") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k x y) (ring_add k x y) = ring_0 (k:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_mul k x x = ring_mul k y (y:A)` THEN
      MATCH_MP_TAC((prove
       (`!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f
                   ==> ring_mul f x x = ring_mul f y y
                       ==> ring_mul f (ring_sub f x y) (ring_add f x y) =
                           ring_0 f`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
    MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC((prove
     (`!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f
                 ==> ring_add f x y = ring_0 f ==> x = ring_neg f y`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the anti-fixed d and its decomposition *)
  SUBGOAL_THEN
   `ring_sub k y0 ((c:A->A) y0) IN ring_carrier k /\
    ~(ring_sub k y0 (c y0) = ring_0 k) /\
    c(ring_sub k y0 (c y0)) = ring_neg k (ring_sub k y0 (c y0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB];
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y:A. ring_sub r y x = ring_neg r (ring_sub r x y)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub k y0 ((c:A->A) y0)` THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A->A`; `d:A`]
    RING_INVOLUTION_ANTIFIXED_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "decd" o CONJUNCT1) THEN
  (* a square root s = u + v d of d *)
  MP_TAC(ISPECL [`k:A ring`; `d:A`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "decd" (fun th -> MP_TAC(MP (SPEC `s:A` th)
    (ASSUME `(s:A) IN ring_carrier k`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k u u) (ring_mul k (ring_mul k v v) (ring_mul k d d)) =
    ring_0 k /\
    ring_mul k (ring_add k (ring_1 k) (ring_1 k)) (ring_mul k u v) =
    ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A->A`; `d:A`]
      RING_INVOLUTION_ANTIFIXED_DECOMPOSITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_0; RING_1; RING_NEG; RING_MUL_LNEG;
                 RING_MUL_RNEG; RING_NEG_NEG] THEN
    UNDISCH_TAC `ring_pow k s 2 = (d:A)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `s:A`)) THEN
    MATCH_MP_TAC((prove
     (`!f u v d:A. field f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
                   d IN ring_carrier f /\ ~(ring_char f divides 2)
                   ==> ring_pow f (ring_add f u (ring_mul f v d)) 2 = d
                       ==> ring_add f
                            (ring_add f (ring_mul f u u)
                              (ring_mul f (ring_mul f v v) (ring_mul f d d)))
                            (ring_mul f
                              (ring_mul f (ring_add f (ring_1 f) (ring_1 f))
                                          (ring_mul f u v)) d) =
                           ring_add f (ring_0 f) (ring_mul f (ring_1 f) d)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW_2; RING_ADD; RING_MUL] THEN
      REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul k (ring_add k (ring_1 k) (ring_1 k)) (ring_mul k u v) =
      ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD; RING_1] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* i = d v / u, anti-fixed with i^2 = -1 *)
  SUBGOAL_THEN
   `ring_mul k d (ring_mul k v (ring_inv k u)) IN ring_carrier k /\
    ring_mul k (ring_mul k d (ring_mul k v (ring_inv k u)))
               (ring_mul k d (ring_mul k v (ring_inv k u))) =
    ring_neg k (ring_1 k) /\
    (c:A->A)(ring_mul k d (ring_mul k v (ring_inv k u))) =
    ring_neg k (ring_mul k d (ring_mul k v (ring_inv k u))) /\
    ~(ring_mul k d (ring_mul k v (ring_inv k u)) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q ==> s) ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      UNDISCH_TAC
       `ring_add k (ring_mul k u u)
                   (ring_mul k (ring_mul k v v) (ring_mul k d d)) =
        ring_0 (k:A ring)` THEN
      MATCH_MP_TAC((prove
       (`!f u v d:A. field f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
                     d IN ring_carrier f /\ ~(u = ring_0 f)
                     ==> ring_add f (ring_mul f u u)
                          (ring_mul f (ring_mul f v v) (ring_mul f d d)) =
                         ring_0 f
                         ==> ring_mul f
                              (ring_mul f d (ring_mul f v (ring_inv f u)))
                              (ring_mul f d (ring_mul f v (ring_inv f u))) =
                             ring_neg f (ring_1 f)`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_LNEG];
      STRIP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul k (ring_mul k d (ring_mul k v (ring_inv k u)))
                   (ring_mul k d (ring_mul k v (ring_inv k u))) =
        ring_neg k (ring_1 (k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(prove
       (`!f:A ring. field f
                    ==> ~(ring_mul f (ring_0 f) (ring_0 f) =
                          ring_neg f (ring_1 f))`,
        FIELD_TAC)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `i = ring_mul k d (ring_mul k v (ring_inv k u)):A` THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A->A`; `i:A`]
    RING_INVOLUTION_ANTIFIXED_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "deci" o CONJUNCT1) THEN
  (* -1 is not a fixed square *)
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier k /\ c b = b /\
          ring_mul k b b = ring_neg k (ring_1 k)
          ==> F`
  (LABEL_TAC "nosq") THENL
   [X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    USE_THEN "sqeq" (MP_TAC o SPECL [`b:A`; `i:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((i:A) = ring_neg k i)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f x:A. field f /\ x IN ring_carrier f /\ ~(x = ring_0 f) /\
                 ~(ring_char f divides 2)
                 ==> ~(x = ring_neg f x)`,
        REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `~((i:A) = ring_neg k i)` THEN ASM_SMT_TAC[];
      UNDISCH_TAC `~((i:A) = ring_neg k i)` THEN
      UNDISCH_TAC `(c:A->A)(ring_neg k i) = ring_neg k i` THEN
      ASM_SIMP_TAC[RING_NEG_NEG] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* sums of two fixed squares are fixed squares *)
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ c x = x /\ y IN ring_carrier k /\ c y = y
            ==> ?w. w IN ring_carrier k /\ c w = w /\
                    ring_add k (ring_mul k x x) (ring_mul k y y) =
                    ring_mul k w w`
  (LABEL_TAC "sos") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_add k x (ring_mul k y i):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; ARITH_EQ]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "deci" (fun th -> MP_TAC(MP (SPEC `t:A` th)
      (ASSUME `(t:A) IN ring_carrier k`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k p p) (ring_mul k q q) = x /\
      ring_mul k (ring_add k (ring_1 k) (ring_1 k)) (ring_mul k p q) =
      (y:A)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `c:A->A`; `i:A`]
        RING_INVOLUTION_ANTIFIXED_DECOMPOSITION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1] THEN
      UNDISCH_TAC `ring_pow k t 2 = ring_add k x (ring_mul k y (i:A))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `t:A`)) THEN
      UNDISCH_TAC `ring_mul k i i = ring_neg k (ring_1 (k:A ring))` THEN
      MATCH_MP_TAC((prove
       (`!f p q x y i:A. field f /\ p IN ring_carrier f /\
                         q IN ring_carrier f /\
                         x IN ring_carrier f /\ y IN ring_carrier f /\
                         i IN ring_carrier f /\ ~(ring_char f divides 2)
                         ==> ring_mul f i i = ring_neg f (ring_1 f)
                             ==> ring_pow f (ring_add f p (ring_mul f q i)) 2 =
                                 ring_add f x (ring_mul f y i)
                                 ==> ring_add f
                                      (ring_sub f (ring_mul f p p)
                                                  (ring_mul f q q))
                                      (ring_mul f
                                        (ring_mul f
                                          (ring_add f (ring_1 f) (ring_1 f))
                                          (ring_mul f p q)) i) =
                                     ring_add f x (ring_mul f y i)`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_POW_2; RING_ADD; RING_MUL] THEN
        REPEAT STRIP_TAC THEN FIELD_TAC THEN ASM_REWRITE_TAC[]))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add k (ring_mul k p p) (ring_mul k q q):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (rhs(concl th) = `x:A` || rhs(concl th) = `y:A`)))) THEN
    MATCH_MP_TAC(RING_RULE
     `!r p q:A.
        ring_add r
         (ring_mul r (ring_sub r (ring_mul r p p) (ring_mul r q q))
                     (ring_sub r (ring_mul r p p) (ring_mul r q q)))
         (ring_mul r
           (ring_mul r (ring_add r (ring_1 r) (ring_1 r)) (ring_mul r p q))
           (ring_mul r (ring_add r (ring_1 r) (ring_1 r)) (ring_mul r p q))) =
        ring_mul r (ring_add r (ring_mul r p p) (ring_mul r q q))
                   (ring_add r (ring_mul r p p) (ring_mul r q q))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* x^2 + y^2 is nonzero for x, y fixed and y nonzero *)
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ c x = x /\ y IN ring_carrier k /\ c y = y /\
            ~(y = ring_0 k)
            ==> ~(ring_add k (ring_mul k x x) (ring_mul k y y) = ring_0 k)`
  (LABEL_TAC "sosnz") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "nosq" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_mul k x (ring_inv k y):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k x x) (ring_mul k y y) = ring_0 (k:A ring)` THEN
    MATCH_MP_TAC((prove
     (`!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                 ~(y = ring_0 f)
                 ==> ring_add f (ring_mul f x x) (ring_mul f y y) = ring_0 f
                     ==> ring_mul f (ring_mul f x (ring_inv f y))
                                    (ring_mul f x (ring_inv f y)) =
                         ring_neg f (ring_1 f)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (N - 1) s_m^2 = N^m - 1 for a nonzero fixed square N = w0^2 *)
  SUBGOAL_THEN
   `!N w0:A. w0 IN ring_carrier k /\ c w0 = w0 /\ ~(w0 = ring_0 k) /\
             N = ring_mul k w0 w0
             ==> !m. ~(m = 0)
                     ==> ?s. s IN ring_carrier k /\ c s = s /\
                             ~(s = ring_0 k) /\
                             ring_mul k (ring_sub k N (ring_1 k))
                                        (ring_mul k s s) =
                             ring_sub k (ring_pow k N m) (ring_1 k)`
  (LABEL_TAC "geom") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `N:A`)) THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
    ASM_CASES_TAC `m = 0` THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[RING_1; RING_MUL; RING_SUB; RING_MUL_RID; ring_pow];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sm:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "sos" (MP_TAC o SPECL [`sm:A`; `ring_pow k w0 m:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `sg:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "sosnz" (MP_TAC o SPECL [`sm:A`; `ring_pow k w0 m:A`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_mul k sg (sg:A)`)) THEN
    REWRITE_TAC[ring_pow] THEN
    UNDISCH_TAC
     `ring_mul k (ring_sub k (ring_mul k w0 w0) (ring_1 k)) (ring_mul k sm sm) =
      ring_sub k (ring_pow k (ring_mul k w0 w0) m) (ring_1 (k:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC((prove
     (`!f w s t:A. field f /\ w IN ring_carrier f /\ s IN ring_carrier f /\
                   t IN ring_carrier f
                   ==> ring_mul f (ring_sub f (ring_mul f w w) (ring_1 f))
                                  (ring_mul f s s) =
                       ring_sub f (ring_mul f t t) (ring_1 f)
                       ==> ring_mul f (ring_sub f (ring_mul f w w) (ring_1 f))
                            (ring_add f (ring_mul f s s) (ring_mul f t t)) =
                           ring_sub f
                            (ring_mul f (ring_mul f w w) (ring_mul f t t))
                            (ring_1 f)`,
      FIELD_TAC))) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  (* the root of unity z *)
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z n = ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A->A) z = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(z = ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(c:A->A)(c z)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w0:A. w0 IN ring_carrier k /\ c w0 = w0 /\
           ring_mul k z ((c:A->A) z) = ring_mul k w0 w0`
  (X_CHOOSE_THEN `w0:A` STRIP_ASSUME_TAC) THENL
   [USE_THEN "deci" (fun th -> MP_TAC(MP (SPEC `z:A` th)
      (ASSUME `(z:A) IN ring_carrier k`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:A`)) THEN
    USE_THEN "sos" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_mul k i i = ring_neg k (ring_1 (k:A ring))` THEN
    MATCH_MP_TAC((prove
     (`!f x y i:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                   i IN ring_carrier f
                   ==> ring_mul f i i = ring_neg f (ring_1 f)
                       ==> ring_mul f (ring_add f x (ring_mul f y i))
                            (ring_add f x (ring_mul f y (ring_neg f i))) =
                           ring_add f (ring_mul f x x) (ring_mul f y y)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k z ((c:A->A) z) = ring_mul k w0 w0` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k ((c:A->A) z) n = ring_1 k` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(c:A->A)(ring_pow k z n)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_mul k w0 w0) n = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_mul k w0 (w0:A)`)) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  USE_THEN "geom" (MP_TAC o SPECL [`ring_mul k w0 (w0:A)`; `w0:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_mul k w0 w0 = ring_1 (k:A ring)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `ring_mul k s1 (s1:A)`)) (concl th))) THEN
    MATCH_MP_TAC((prove
     (`!f a s:A. field f /\ a IN ring_carrier f /\ s IN ring_carrier f /\
                 ~(s = ring_0 f)
                 ==> ring_mul f (ring_sub f a (ring_1 f)) (ring_mul f s s) =
                     ring_sub f (ring_1 f) (ring_1 f)
                     ==> a = ring_1 f`,
      FIELD_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k z ((c:A->A) z) = ring_1 k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[]);;

(* In Galois group form, for any base: c IN galois_group(k,l) h with c c =
   1 and c <> 1. *)

let GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY = prove
 (`!(h:A->B) k l c z n.
        algebraically_closed_field l /\ ring_char l = 0 /\
        c IN group_carrier(galois_group(k,l) h) /\
        group_mul (galois_group(k,l) h) c c = group_id (galois_group(k,l) h) /\
        ~(c = group_id (galois_group(k,l) h)) /\
        z IN ring_carrier l /\ ~(n = 0) /\ ring_pow l z n = ring_1 l
        ==> c z = ring_inv l z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_AUTOMORPHISM_INVOLUTION_ROOT_OF_UNITY THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(c:B->B) o c`)) THEN
    REWRITE_TAC[o_THM; I_THM];
    UNDISCH_TAC `~(c:B->B = I)` THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "permutes"))
          (concl th))) THEN
    REWRITE_TAC[permutes] THEN ASM_MESON_TAC[]]);;
