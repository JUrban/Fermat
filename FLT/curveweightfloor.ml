(* ========================================================================= *)
(* The weight floor divisor on a cover of the j-line and floor divisors,     *)
(* with no new constant. For y in a curve l over k and m a natural number,   *)
(* the divisor with value (2 m ord y) div 3 at the zeros of y, (m ord (y -   *)
(* 1728)) div 2 at the zeros of y - 1728 and m ord y at the poles exists,    *)
(* and when every zero of y has order 3 and every zero of y - 1728 order 2   *)
(* its degree is m [l:k(y)] / 6. For f nonzero and x transcendental, the     *)
(* floor divisor of m (ord f - min(0, ord x)) / d has d deg <= m [l:k(x)],   *)
(* with exactness at every place when equality holds.                        *)
(*                                                                           *)
(* Weight floor: a function on the places with finite support is a divisor   *)
(* (CURVE_DIVISOR_OF_FINITE_SUPPORT); under the order hypotheses the divisor *)
(* satisfies 6 d = 4m Z0 + 3m Z1 - 6m P pointwise                            *)
(* (CURVE_WEIGHT_FLOOR_DIVISOR_EQ), with Z0, Z1 the zero divisors of y and y *)
(* - 1728 and P the pole divisor of y, each of degree [l:k(y)]               *)
(* (CURVE_ZERO_DIVISOR_DEGREE_GEN, CURVE_POLE_DIVISOR_DEGREE_GEN), so no     *)
(* sums over places, place degrees or characteristic arguments are needed.   *)
(* Floors: Euclidean division gives d ((m c) div d) <= m c for every integer *)
(* c (ISUM_FLOOR_DIV_LE, with equality at each term when the sums agree,     *)
(* ISUM_FLOOR_DIV_EQ), and the divisor div(f) + poles(x) has degree [l:k(x)] *)
(* (CURVE_FLOOR_DIVISOR_BASE).                                               *)
(*                                                                           *)
(* A divisor is an element of free_abelian_group {w | curve_place (k,l) h w} *)
(* with values dest_frag; the division is div on int (Euclidean) and min is  *)
(* min on int; the numeral 1728 of l is ring_of_num l 1728, with y - 1728 as *)
(* an equation y1 = ring_sub l y (ring_of_num l 1728); [l:k(x)] is           *)
(* extension_degree (subfield_generated l (x INSERT IMAGE h (ring_carrier    *)
(* k)),l) I. Some hypotheses are kept where the proofs do not need them.     *)
(* ========================================================================= *)

needs "FLT/curvezeros.ml";;

(* ------------------------------------------------------------------------- *)
(* Divisors with prescribed values on the places                             *)
(* ------------------------------------------------------------------------- *)

(* a function on the places with finite support is a divisor *)
let CURVE_DIVISOR_OF_FINITE_SUPPORT = prove
 (`!k l (h:A->B) (f:(B->bool)->int).
        FINITE {w | curve_place (k,l) h w /\ ~(f w = &0)}
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                !w. curve_place (k,l) h w ==> dest_frag d w = f w`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `mk_frag (\w. if curve_place (k,l) (h:A->B) w
                 then (f:(B->bool)->int) w else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w. if curve_place (k,l) (h:A->B) w
                            then (f:(B->bool)->int) w else &0)) =
    (\w. if curve_place (k,l) (h:A->B) w then f w else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w | curve_place (k,l) (h:A->B) w /\ ~((f:(B->bool)->int) w = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  MESON_TAC[]);;

(* on a curve every element has finitely many zeros and poles *)
let CURVE_ORD_SUPPORT_FINITE = prove
 (`!k l (h:A->B) x.
        curve_over (k,l) h /\ x IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w x = &0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0; EMPTY_GSPEC; FINITE_EMPTY];
    MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors] o
      CONJUNCT1 o MATCH_MP CURVE_OVER_IMP) THEN
    ASM_REWRITE_TAC[]]);;

(* the zero divisor of any element when l is finite over some k(x), as the   *)
(* pole divisor of its inverse                                               *)
let CURVE_ZERO_DIVISOR_EXISTS_GEN = prove
 (`!k l (h:A->B) x y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                !w. curve_place (k,l) h w
                    ==> dest_frag d w = max (&0) (curve_ord l w y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `ring_inv l (y:B)`]
    CURVE_POLE_DIVISOR_EXISTS_GEN) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:(B->bool)frag` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[INT_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The weight floor divisor                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIGHT_FLOOR_DIVISOR_EXISTS = prove
 (`!k l (h:A->B) y y1 m.
        field_extension (k,l) h /\ curve_over (k,l) h /\ y IN ring_carrier l /\
        y1 = ring_sub l y (ring_of_num l 1728)
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                !w. curve_place (k,l) h w
                    ==> dest_frag d w =
                        (if &0 < curve_ord l w y
                         then (&2 * &m * curve_ord l w y) div &3 else &0) +
                        (if &0 < curve_ord l w y1
                         then (&m * curve_ord l w y1) div &2 else &0) +
                        (if curve_ord l w y < &0 then &m * curve_ord l w y
                         else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y1:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `(y1:B) = ring_sub l y (ring_of_num l 1728)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC CURVE_DIVISOR_OF_FINITE_SUPPORT THEN BETA_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w y = &0)} UNION
    {w | curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w y1 = &0)}` THEN
  ASM_SIMP_TAC[FINITE_UNION; CURVE_ORD_SUPPORT_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_ord l w (y:B) = &0` THEN
  ASM_CASES_TAC `curve_ord l w (y1:B) = &0` THEN
  ASM_SIMP_TAC[INT_LT_REFL; INT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the weight floor divisor                                    *)
(* ------------------------------------------------------------------------- *)

(* the values: 6 d = 4m Z0 + 3m Z1 - 6m P at one place *)
let CURVE_WEIGHT_FLOOR_ARITH = prove
 (`!(m:num) (a:int) (b:int).
        (&0 < a ==> a = &3) /\ (&0 < b ==> b = &2)
        ==> &6 * ((if &0 < a then (&2 * &m * a) div &3 else &0) +
                  (if &0 < b then (&m * b) div &2 else &0) +
                  (if a < &0 then &m * a else &0)) =
            (&4 * &m) * max (&0) a + (&3 * &m) * max (&0) b +
            --(&6 * &m) * max (&0) (--a)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(&2 * &m * &3) div &3 = &2 * &m /\ (&m * &2) div &2 = &m:int`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP (INT_ARITH
     `!a:int. (&0 < a ==> a = &3) ==> a < &0 \/ a = &0 \/ a = &3`))
   (MP_TAC o MATCH_MP (INT_ARITH
     `!b:int. (&0 < b ==> b = &2) ==> b <= &0 \/ b = &2`))) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INT_ARITH `!x:int. x < &0 ==> ~(&0 < x) /\ max (&0) x = &0 /\
                                   max (&0) (--x) = --x`;
               INT_ARITH `!x:int. x <= &0 ==> ~(&0 < x) /\
                                    max (&0) x = &0`] THEN
  REWRITE_TAC[INT_MAX] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* 6 d = 4m Z0 + 3m Z1 - 6m P as divisors, Z0 and Z1 the zero divisors of y  *)
(* and y1, P the pole divisor of y                                           *)
let CURVE_WEIGHT_FLOOR_DIVISOR_EQ = prove
 (`!k l (h:A->B) y y1 m d z0 z1 p0.
        (!w. curve_place (k,l) h w /\ &0 < curve_ord l w y
             ==> curve_ord l w y = &3) /\
        (!w. curve_place (k,l) h w /\ &0 < curve_ord l w y1
             ==> curve_ord l w y1 = &2) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag d w =
                 (if &0 < curve_ord l w y
                  then (&2 * &m * curve_ord l w y) div &3 else &0) +
                 (if &0 < curve_ord l w y1
                  then (&m * curve_ord l w y1) div &2 else &0) +
                 (if curve_ord l w y < &0 then &m * curve_ord l w y
                  else &0)) /\
        z0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag z0 w = max (&0) (curve_ord l w y)) /\
        z1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag z1 w = max (&0) (curve_ord l w y1)) /\
        p0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag p0 w = max (&0) (--(curve_ord l w y)))
        ==> frag_cmul (&6) d =
            frag_add (frag_cmul (&4 * &m) z0)
             (frag_add (frag_cmul (&3 * &m) z1)
                       (frag_cmul (--(&6 * &m)) p0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_DIVISOR_EQ) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_ADD] THEN
  RULE_ASSUM_TAC(fun th ->
    try MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) w`)
    with Failure _ -> th) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_WEIGHT_FLOOR_ARITH THEN
  CONJ_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CURVE_WEIGHT_FLOOR_DIVISOR_DEGREE = prove
 (`!k l (h:A->B) y y1 m d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h y /\
        finite_extension
            (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
            (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
        y1 = ring_sub l y (ring_of_num l 1728) /\
        (!w. curve_place (k,l) h w /\ &0 < curve_ord l w y
             ==> curve_ord l w y = &3) /\
        (!w. curve_place (k,l) h w /\ &0 < curve_ord l w y1
             ==> curve_ord l w y1 = &2) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag d w =
                 (if &0 < curve_ord l w y
                  then (&2 * &m * curve_ord l w y) div &3 else &0) +
                 (if &0 < curve_ord l w y1
                  then (&m * curve_ord l w y1) div &2 else &0) +
                 (if curve_ord l w y < &0 then &m * curve_ord l w y else &0))
        ==> &6 * curve_divisor_degree (k,l) h d =
            &m * &(extension_degree
                   (subfield_generated l
                    (y INSERT IMAGE h (ring_carrier k)),l) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(y1:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `(y1:B) = ring_sub l y (ring_of_num l 1728)` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `y:B`]
    CURVE_ZERO_DIVISOR_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `y1:B`]
    CURVE_ZERO_DIVISOR_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
    CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `ring_0 k:A`;
                 `z0:(B->bool)frag`] CURVE_ZERO_DIVISOR_DEGREE_GEN) THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
  REWRITE_TAC[MATCH_MP RING_SUB_RZERO (ASSUME `(y:B) IN ring_carrier l`)] THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`;
                 `ring_of_num k 1728:A`; `z1:(B->bool)frag`]
    CURVE_ZERO_DIVISOR_DEGREE_GEN) THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`;
                 `p0:(B->bool)frag`] CURVE_POLE_DIVISOR_DEGREE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `y1:B`; `m:num`;
                 `d:(B->bool)frag`; `z0:(B->bool)frag`; `z1:(B->bool)frag`;
                 `p0:(B->bool)frag`] CURVE_WEIGHT_FLOOR_DIVISOR_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `curve_divisor_degree (k,l) (h:A->B)`) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Floors in integer sums and in frags                                       *)
(* ------------------------------------------------------------------------- *)

(* d times the sum of the floors (m c w) div d is at most m times the sum *)
let ISUM_FLOOR_DIV_LE = prove
 (`!s (c:A->int) (m:int) (d:int).
        FINITE s /\ &0 < d
        ==> d * isum s (\w. (m * c w) div d) <= m * isum s (\w. c w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC ISUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`d:int`; `m * (c:A->int) w`; `(m * (c:A->int) w) div d`]
    INT_LE_DIV_EQ) THEN
  ASM_REWRITE_TAC[INT_LE_REFL]);;

(* equality in ISUM_FLOOR_DIV_LE forces d ((m c w) div d) = m c w at each w *)
let ISUM_FLOOR_DIV_EQ = prove
 (`!s (c:A->int) (m:int) (d:int).
        FINITE s /\ &0 < d /\ (!w. ~(w IN s) ==> c w = &0) /\
        d * isum s (\w. (m * c w) div d) = m * isum s (\w. c w)
        ==> !w. d * ((m * c w) div d) = m * c w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. m * (c:A->int) w - d * ((m * c w) div d)`;
                 `s:A->bool`] ISUM_POS_EQ_0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`d:int`; `m * (c:A->int) w`;
                     `(m * (c:A->int) w) div d`] INT_LE_DIV_EQ) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL; ETA_AX] THEN INT_ARITH_TAC];
    DISCH_TAC THEN X_GEN_TAC `w:A` THEN
    ASM_CASES_TAC `(w:A) IN s` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[INT_MUL_RZERO; INT_DIV_ZERO]]]);;

(* the floor (m g w) div d of a frag g, a frag inside the support of g *)
let FRAG_FLOOR_DIV = prove
 (`!(g:A frag) s (m:int) (d:int).
        g IN group_carrier(free_abelian_group s)
        ==> ?e. e IN group_carrier(free_abelian_group s) /\
                frag_support e SUBSET frag_support g /\
                !w. dest_frag e w = (m * dest_frag g w) div d`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `mk_frag (\w:A. (m * dest_frag (g:A frag) w) div d)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w:A. (m * dest_frag (g:A frag) w) div d)) =
    (\w. (m * dest_frag g w) div d)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (g:A frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `w:A` THEN
    ASM_CASES_TAC `dest_frag (g:A frag) w = &0` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_DIV_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support (mk_frag (\w:A. (m * dest_frag (g:A frag) w) div d))
    SUBSET frag_support g`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
    X_GEN_TAC `w:A` THEN
    ASM_CASES_TAC `dest_frag (g:A frag) w = &0` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_DIV_ZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:A frag) IN group_carrier(free_abelian_group s)` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `frag_support (g:A frag)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degrees as plain sums; the divisor g = div(f) + poles(x)                  *)
(* ------------------------------------------------------------------------- *)

(* with all places of degree 1, a degree is a sum over a finite superset of  *)
(* the support made of places                                                *)
let CURVE_DIVISOR_DEGREE_ISUM_RATIONAL = prove
 (`!k l (h:A->B) d s.
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        FINITE s /\ (!w. w IN s ==> curve_place (k,l) h w) /\
        frag_support d SUBSET s
        ==> curve_divisor_degree (k,l) h d = isum s (\w. dest_frag d w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `s:(B->bool)->bool`] CURVE_DIVISOR_DEGREE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[INT_MUL_RID]);;

(* places of degree 1, and the divisor ord f - min(0, ord x) of degree       *)
(* [l:k(x)]                                                                  *)
let CURVE_FLOOR_DIVISOR_BASE = prove
 (`!k l (h:A->B) x f.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> (!w. curve_place (k,l) h w
                 ==> curve_place_degree (k,l) h w = 1) /\
            ?g. g IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> dest_frag g w =
                         curve_ord l w f - min (&0) (curve_ord l w x)) /\
                curve_divisor_degree (k,l) h g =
                &(extension_degree
                  (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_OVER_ALGCLOSED_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`]
    CURVE_POLE_DIVISOR_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `frag_add (p:(B->bool)frag) b` THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `frag_add (p:(B->bool)frag) b =
      group_mul (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) p b`
    SUBST1_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP];
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_ADD] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
    MATCH_MP_TAC CURVE_POLE_DIVISOR_DEGREE_GEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The floor divisor: the degree bound and exactness                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_FLOOR_DIVISOR_DEGREE_LE = prove
 (`!k l (h:A->B) x f m d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        (!v. curve_place (k,l) h v
             ==> min (&0) (curve_ord l v x) <= curve_ord l v f) /\
        0 < d
        ==> ?e. e IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!v. curve_place (k,l) h v
                     ==> dest_frag e v =
                         (&m * (curve_ord l v f - min (&0) (curve_ord l v x)))
                          div &d) /\
                &d * curve_divisor_degree (k,l) h e <=
                &m * &(extension_degree
                       (subfield_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `f:B`]
    CURVE_FLOOR_DIVISOR_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (g:(B->bool)frag) ==> curve_place (k,l) (h:A->B) w`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:(B->bool)frag`; `{w | curve_place (k,l) (h:A->B) w}`;
                 `&m:int`; `&d:int`] FRAG_FLOOR_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:(B->bool)frag` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:(B->bool)frag`;
                 `frag_support (g:(B->bool)frag)`]
                     CURVE_DIVISOR_DEGREE_ISUM_RATIONAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->bool)frag`;
                 `frag_support (g:(B->bool)frag)`]
                     CURVE_DIVISOR_DEGREE_ISUM_RATIONAL) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET_REFL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`frag_support (g:(B->bool)frag)`;
                 `dest_frag (g:(B->bool)frag)`; `&m:int`; `&d:int`]
    ISUM_FLOOR_DIV_LE) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; INT_OF_NUM_LT]);;

let CURVE_FLOOR_DIVISOR_DEGREE_EQ_EXACT = prove
 (`!k l (h:A->B) x f m d e.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        (!v. curve_place (k,l) h v
             ==> min (&0) (curve_ord l v x) <= curve_ord l v f) /\
        0 < d /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!v. curve_place (k,l) h v
             ==> dest_frag e v =
                 (&m * (curve_ord l v f - min (&0) (curve_ord l v x)))
                  div &d) /\
        &d * curve_divisor_degree (k,l) h e =
        &m * &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I)
        ==> !v. curve_place (k,l) h v
                ==> &d * dest_frag e v =
                    &m * (curve_ord l v f - min (&0) (curve_ord l v x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `f:B`]
    CURVE_FLOOR_DIVISOR_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (g:(B->bool)frag) ==> curve_place (k,l) (h:A->B) w`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. dest_frag (e:(B->bool)frag) w =
        (&m * dest_frag (g:(B->bool)frag) w) div &d`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `dest_frag (e:(B->bool)frag) w = &0 /\
      dest_frag (g:(B->bool)frag) w = &0`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY UNDISCH_TAC
       [`(g:(B->bool)frag) IN
         group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`;
        `(e:(B->bool)frag) IN
         group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`]
      THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
      UNDISCH_TAC `~curve_place (k,l) (h:A->B) w` THEN MESON_TAC[];
      REWRITE_TAC[INT_MUL_RZERO; INT_DIV_ZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support (e:(B->bool)frag) SUBSET frag_support (g:(B->bool)frag)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `dest_frag (g:(B->bool)frag) w = &0` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_DIV_ZERO];
    ALL_TAC] THEN
  UNDISCH_TAC
   `&d * curve_divisor_degree (k,l) (h:A->B) e =
    &m * &(extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I)`
  THEN MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:(B->bool)frag`;
                 `frag_support (g:(B->bool)frag)`]
                     CURVE_DIVISOR_DEGREE_ISUM_RATIONAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->bool)frag`;
                 `frag_support (g:(B->bool)frag)`]
                     CURVE_DIVISOR_DEGREE_ISUM_RATIONAL) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`frag_support (g:(B->bool)frag)`;
                 `dest_frag (g:(B->bool)frag)`; `&m:int`; `&d:int`]
    ISUM_FLOOR_DIV_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; INT_OF_NUM_LT] THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM];
    DISCH_TAC] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_SIMP_TAC[]);;
