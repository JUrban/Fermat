(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two residues of a  *)
(* common integer are regular at the ordinary affine places fixed by the     *)
(* square of Frobenius.                                                      *)
(*                                                                           *)
(* A prolongation tuple (redbar,iota,(w1,r1),(w2,r2))                        *)
(* (FLT/modcurve_prolongtuple.ml) over a place specialization sp; u a        *)
(* place of the function field of level N over k that is fixed by the        *)
(* square of Frobenius, affine and not supersingular; f a function of level  *)
(* N q in w1 and in w2 that is regular at every place whose first reduction  *)
(* is u.                                                                     *)
(*                                                                           *)
(* X0NQ_FIXED_ORD_OF_ORDER_LAW: if the tuple has the order law at the fixed  *)
(* places (the sum over the places above u of the orders of a function is    *)
(* the order of its first residue at u plus the order of its second residue  *)
(* at Frobenius u), then the first residue of f is regular at u and the      *)
(* second at Frobenius u.                                                    *)
(*                                                                           *)
(* The proof. The modular unit t = Delta(z) / Delta(q z) and its image       *)
(* t' = q^12 / t under the Atkin-Lehner automorphism lie in w1 and in w2;    *)
(* the first residue of t has order 0 at u and at Frobenius u and its        *)
(* second residue is 0; for t' the two sides are exchanged; t and t' have    *)
(* no zero and no pole above an affine place (X0NQ_TUPLE_MODULAR_UNIT,       *)
(* X0NQ_TUPLE_MODULAR_UNIT_OVER_AFFINE). If the first residue of f is not    *)
(* 0, let g = f + t' where the second residue of f is 0 or has positive      *)
(* order at Frobenius u, and g = f otherwise. Then g is regular above u,     *)
(* its first residue is that of f, and its second residue is not 0 and of    *)
(* order at most 0 at Frobenius u; the order law for g gives a sum that is   *)
(* not negative, so the order of the first residue of f is not negative.     *)
(* The other half is the same with t (TWO_SIDED_REGULARITY_OF_SUM_LAW).      *)
(*                                                                           *)
(* General lemmas, in this order: TWO_SIDED_REGULARITY_OF_SUM_LAW,           *)
(* CURVE_DIVISOR_IMAGE_COEFF_NONNEG, CURVE_ORD_ADD_POS_UNIT.                 *)
(* ========================================================================= *)

let mg_x0model_fixedord_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_assembly.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_charts.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_fst.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frobaffine.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_explicit.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_coords.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_spplaced7inf_state.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesjq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_unit.ml";;
type_invention_error := true;;

let mg_x0model_fixedord_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas                                                            *)
(* ------------------------------------------------------------------------- *)

(* Two-sided regularity from a sum law. Two sets w1, w2 with additive maps   *)
(* p1, p2 into a set c with zero z and order functions o1, o2 such that      *)
(* o1(p1 x) + o2(p2 x) is not negative for the common elements x with reg x  *)
(* whose two images are not zero. If t1 has p2 t1 = z and o1(p1 t1) = 0, and *)
(* t2 the same with the sides exchanged, then every common element f with    *)
(* reg f has o1(p1 f) and o2(p2 f) not negative: add t2 (or t1) to f where   *)
(* the other image is zero or of positive order.                             *)
let TWO_SIDED_REGULARITY_OF_SUM_LAW = prove
 (`!(w1:A->bool) w2 (p1:A->B) (p2:A->B) (add:A->A->A) (adk:B->B->B) (z:B) c
    (o1:B->int) (o2:B->int) (reg:A->bool) t1 t2.
        (!x y. x IN w1 /\ y IN w1
               ==> add x y IN w1 /\ p1(add x y) = adk (p1 x) (p1 y)) /\
        (!x y. x IN w2 /\ y IN w2
               ==> add x y IN w2 /\ p2(add x y) = adk (p2 x) (p2 y)) /\
        (!x y. reg x /\ reg y ==> reg(add x y)) /\
        (!x. x IN w1 /\ x IN w2 /\ reg x /\ ~(p1 x = z) /\ ~(p2 x = z)
             ==> &0 <= o1(p1 x) + o2(p2 x)) /\
        (!x. x IN w1 ==> p1 x IN c) /\ (!x. x IN w2 ==> p2 x IN c) /\
        (!a. a IN c ==> adk a z = a /\ adk z a = a) /\
        (!a b. a IN c /\ b IN c /\ ~(a = z) /\ ~(b = z) /\
               &0 < o1 a /\ o1 b = &0
               ==> ~(adk a b = z) /\ o1(adk a b) = &0) /\
        (!a b. a IN c /\ b IN c /\ ~(a = z) /\ ~(b = z) /\
               &0 < o2 a /\ o2 b = &0
               ==> ~(adk a b = z) /\ o2(adk a b) = &0) /\
        t1 IN w1 /\ t1 IN w2 /\ reg t1 /\ p2 t1 = z /\ ~(p1 t1 = z) /\
        o1(p1 t1) = &0 /\
        t2 IN w1 /\ t2 IN w2 /\ reg t2 /\ p1 t2 = z /\ ~(p2 t2 = z) /\
        o2(p2 t2) = &0
        ==> !f. f IN w1 /\ f IN w2 /\ reg f
                ==> (~(p1 f = z) ==> &0 <= o1(p1 f)) /\
                    (~(p2 f = z) ==> &0 <= o2(p2 f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;4;5;6]) THEN
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) (9--20)) THEN
    LABEL_TAC "H3" (el 3 ths) THEN
    LABEL_TAC "H7" (el 7 ths) THEN LABEL_TAC "H8" (el 8 ths)) THEN
  X_GEN_TAC `f:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(add:A->A->A) f t2 IN w1 /\ add f t2 IN w2 /\ (reg:A->bool)(add f t2) /\
    (p1:A->B)(add f t2) = p1 f /\
    (p2:A->B)(add f t2) = (adk:B->B->B) (p2 f) (p2 t2) /\
    add f t1 IN w1 /\ add f t1 IN w2 /\ reg(add f t1) /\
    p2(add f t1) = p2 f /\ p1(add f t1) = adk (p1 f) (p1 t1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ASM_CASES_TAC `(p2:A->B) f = z` THENL
     [REMOVE_THEN "H3" (MP_TAC o SPEC `(add:A->A->A) f t2`) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (o2:B->int) ((p2:A->B) f)` THENL
     [REMOVE_THEN "H8" (MP_TAC o SPECL [`(p2:A->B) f`; `(p2:A->B) t2`]) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "H3" (MP_TAC o SPEC `(add:A->A->A) f t2`) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      REMOVE_THEN "H3" (MP_TAC o SPEC `f:A`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(&0 < (o2:B->int) ((p2:A->B) f))` THEN INT_ARITH_TAC];
    ASM_CASES_TAC `(p1:A->B) f = z` THENL
     [REMOVE_THEN "H3" (MP_TAC o SPEC `(add:A->A->A) f t1`) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (o1:B->int) ((p1:A->B) f)` THENL
     [REMOVE_THEN "H7" (MP_TAC o SPECL [`(p1:A->B) f`; `(p1:A->B) t1`]) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "H3" (MP_TAC o SPEC `(add:A->A->A) f t1`) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      REMOVE_THEN "H3" (MP_TAC o SPEC `f:A`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(&0 < (o1:B->int) ((p1:A->B) f))` THEN INT_ARITH_TAC]]);;

(* The coefficient of the image of the divisor of a function x under a map   *)
(* of places is not negative at a point over which x is regular.             *)
let CURVE_DIVISOR_IMAGE_COEFF_NONNEG = prove
 (`!k l (h:A->B) (phi:(B->bool)->C) D x y.
        D IN group_carrier(free_abelian_group {W | curve_place (k,l) h W}) /\
        (!W. curve_place (k,l) h W ==> dest_frag D W = curve_ord l W x) /\
        (!W. curve_place (k,l) h W /\ phi W = y ==> x IN W)
        ==> &0 <= dest_frag (frag_extend (frag_of o phi) D) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN MATCH_MP_TAC ISUM_POS_LE THEN
  X_GEN_TAC `W:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) W` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[]);;

(* At a place of a curve, a function of positive order plus a function of    *)
(* order zero is not zero and has order zero.                                *)
let CURVE_ORD_ADD_POS_UNIT = prove
 (`!k l (h:A->B) w a b.
        curve_place (k,l) h w /\
        a IN ring_carrier l /\ b IN ring_carrier l /\
        ~(a = ring_0 l) /\ ~(b = ring_0 l) /\
        &0 < curve_ord l w a /\ curve_ord l w b = &0
        ==> ~(ring_add l a b = ring_0 l) /\
            curve_ord l w (ring_add l a b) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`]
      CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < curve_ord (l:B ring) w a` THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `b:B`;
                   `a:B`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_add l (b:B) a = ring_add l a b` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The two residue maps of a tuple, read in the function field over k        *)
(* ------------------------------------------------------------------------- *)

(* For each of the two prolongations of a tuple: its ring lies in the field  *)
(* of level N q and is closed under addition, the residue followed by iota   *)
(* is additive with values in the function field of level N over k, and it   *)
(* vanishes exactly where the residue does.                                  *)
let X0NQ_TUPLE_IOTA_RESIDUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k /\ field kr /\ ~(N = 0) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> (!x. x IN w1
                 ==> x IN ring_carrier(modular_function_field_bar k0 hq (N *
                     q)) /\
                     r1 x IN ring_carrier(x0_function_field_full kr N) /\
                     iota(r1 x) IN ring_carrier(x0_function_field k N) /\
                     (iota(r1 x) = ring_0(x0_function_field k N) <=>
                      r1 x = ring_0(x0_function_field_full kr N))) /\
            (!x. x IN w2
                 ==> x IN ring_carrier(modular_function_field_bar k0 hq (N *
                     q)) /\
                     r2 x IN ring_carrier(x0_function_field_full kr N) /\
                     iota(r2 x) IN ring_carrier(x0_function_field k N) /\
                     (iota(r2 x) = ring_0(x0_function_field k N) <=>
                      r2 x = ring_0(x0_function_field_full kr N))) /\
            (!x y. x IN w1 /\ y IN w1
                   ==> ring_add (modular_function_field_bar k0 hq (N * q)) x y
                       IN w1 /\
                       iota(r1(ring_add (modular_function_field_bar k0 hq (N *
                           q)) x y)) =
                       ring_add (x0_function_field k N) (iota(r1 x)) (iota(r1
                           y))) /\
            (!x y. x IN w2 /\ y IN w2
                   ==> ring_add (modular_function_field_bar k0 hq (N * q)) x y
                       IN w2 /\
                       iota(r2(ring_add (modular_function_field_bar k0 hq (N *
                           q)) x y)) =
                       ring_add (x0_function_field k N) (iota(r2 x)) (iota(r2
                           y))) /\
            iota(ring_0(x0_function_field_full kr N)) =
                ring_0(x0_function_field k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    ASSUME_TAC(el 2 ths) THEN
    STRIP_ASSUME_TAC(MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 ths)) THEN
    MP_TAC(MATCH_MP CHART_FIBRE_REGPRO_RING (el 5 ths))) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "S2" (el 2 ths) THEN LABEL_TAC "C2" (el 5 ths) THEN
    LABEL_TAC "A2" (el 9 ths)) THEN
  SUBGOAL_THEN
   `field(x0_function_field_full (kr:C ring) N) /\ field(x0_function_field (k:A
       ring) N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD] THEN
    REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(x0_function_field_full (kr:C ring) N)
        ==> (iota:(((1->num)->C)#((1->num)->C)->bool) ->
            (((1->num)->A)#((1->num)->A)->bool)) a IN
            ring_carrier(x0_function_field (k:A ring) N) /\
            (iota a = ring_0(x0_function_field (k:A ring) N) <=>
             a = ring_0(x0_function_field_full kr N))`
  (LABEL_TAC "IK") THENL
   [X_GEN_TAC `a:((1->num)->C)#((1->num)->C)->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `a = ring_0(x0_function_field_full (kr:C ring) N)` THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (kr:C ring) N`; `x0_function_field (k:A ring) N`;
      `iota:(((1->num)->C)#((1->num)->C)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`;
          `a:((1->num)->C)#((1->num)->C)->bool`]
     FIELD_HOMOMORPHISM_IMAGE_NONZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool) ->
       (((1->num)->A)#((1->num)->A)->bool)) (ring_0(x0_function_field_full
       (kr:C ring) N)) =
    ring_0(x0_function_field (k:A ring) N)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN w1 ==> (x:((1->num)->B)#((1->num)->B)->bool) IN
       ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))) /\
    (!x. x IN w2 ==> (x:((1->num)->B)#((1->num)->B)->bool) IN
        ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
        `y:((1->num)->B)#((1->num)->B)->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (kr:C ring) N`; `x0_function_field (k:A ring) N`;
      `iota:(((1->num)->C)#((1->num)->C)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`] RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
        `y:((1->num)->B)#((1->num)->B)->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (kr:C ring) N`; `x0_function_field (k:A ring) N`;
      `iota:(((1->num)->C)#((1->num)->C)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`] RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modular unit in a tuple                                               *)
(* ------------------------------------------------------------------------- *)

(* The modular unit u = Delta(z) / Delta(q z) over k0 and its image under    *)
(* the Atkin-Lehner automorphism, which is q^12 / u: both lie in both rings  *)
(* of a tuple; the first residue of u is not zero and its second residue is  *)
(* zero; for the image it is the other way round, with second residue the    *)
(* first residue of u. (The image is a constant of the maximal ideal of v    *)
(* times the inverse of a unit of the first ring.)                           *)
let X0NQ_TUPLE_MODULAR_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N)
            /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            atkin_lehner_bar k0 hq N q u IN
                ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            u IN w1 /\ ~(r1 u = ring_0(x0_function_field_full kr N)) /\
            atkin_lehner_bar k0 hq N q u IN w1 /\
            r1(atkin_lehner_bar k0 hq N q u) = ring_0(x0_function_field_full kr
                N) /\
            u IN w2 /\ r2 u = ring_0(x0_function_field_full kr N) /\
            atkin_lehner_bar k0 hq N q u IN w2 /\ r2(atkin_lehner_bar k0 hq N q
                u) = r1 u /\
            atkin_lehner_bar k0 hq N q u =
            ring_mul (modular_function_field_bar k0 hq (N * q)) (laurent_const
                k0 (hq(&q pow 12)))
                     (ring_inv (modular_function_field_bar k0 hq (N * q)) u) /\
            hq(&q pow 12) IN ring_carrier k0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "u")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
                 `q:num`; `12`] VALUATION_LIES_OVER_POW_NONUNIT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `c = (hq:real->B)(&q pow 12)` THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(INST [`u:((1->num)->B)#((1->num)->B)->bool`,
      `f:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0F_MODULAR_UNIT_FST_INTEGER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "RP1" (el 4 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "RP1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING rp) in
    LABEL_TAC "R1C" (el 5 ths) THEN LABEL_TAC "R1M" (el 11 ths)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`; `laurent_const (kr:C ring) o
        (res:B->C)`; `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`;
        `u:((1->num)->B)#((1->num)->B)->bool`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`; `laurent_const (kr:C ring) o
        (res:B->C)`; `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`] CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ (SPEC `c:B` (CONJUNCT1 th))
                                   (SPEC `c:B` (CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_ATKIN_LEHNER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REMOVE_THEN "R1C" (MP_TAC o SPEC `ring_inv (modular_function_field_bar (k0:B
      ring) hq (N * q)) (u:((1->num)->B)#((1->num)->B)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "R1M" (MP_TAC o SPECL
   [`laurent_const (k0:B ring) c`; `ring_inv (modular_function_field_bar (k0:B
       ring) hq (N * q)) (u:((1->num)->B)#((1->num)->B)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN STRIP_TAC THEN
  MP_TAC(INST [`u:((1->num)->B)#((1->num)->B)->bool`,
      `x:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0NQ_TUPLE_SND_ATKIN_LEHNER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `u:((1->num)->B)#((1->num)->B)->bool`]
    ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`atkin_lehner_bar (k0:B ring) hq N q
      (u:((1->num)->B)#((1->num)->B)->bool)`,
      `x:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0NQ_TUPLE_SND_ATKIN_LEHNER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* Over an affine place of the residue curve the modular unit and its image  *)
(* under the Atkin-Lehner automorphism are regular: at a place W of level    *)
(* N q whose first reduction holds j, the function j is regular at W, so     *)
(* the unit has order 0 there, and its image is a constant times its         *)
(* inverse.                                                                  *)
let X0NQ_TUPLE_MODULAR_UNIT_OVER_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u W.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N)
            /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) W /\
        modular_jq k IN place_spec_reduce_fst k0 hq N q sp W
        ==> u IN W /\ atkin_lehner_bar k0 hq N q u IN W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "u")) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 11 ths; el 12 ths]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring] o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
                     CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 2 ths) THEN LABEL_TAC "CW" (el 6 ths)) THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) hq IN W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
       `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      X0NQ_FULL_CHARTS_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
          `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
          `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
      `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
            hecke_alpha_bar k0 N q x IN
                (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}`]
     X0NQ_PLACE_SPEC_J_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM place_spec_reduce_fst] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `u:((1->num)->B)#((1->num)->B)->bool`]
                     X0NQ_MODULAR_UNIT_ORD_REGULAR_J) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:((1->num)->B)#((1->num)->B)->bool) IN W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
       q)`; `laurent_const (k0:B ring)`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                       `u:((1->num)->B)#((1->num)->B)->bool`]
                       CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
      (u:((1->num)->B)#((1->num)->B)->bool) IN W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
       q)`; `laurent_const (k0:B ring)`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `ring_inv
                       (modular_function_field_bar (k0:B ring) hq (N * q))
                       (u:((1->num)->B)#((1->num)->B)->bool)`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
        q)`; `laurent_const (k0:B ring)`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                       `u:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_INV)
                       THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_NEG_0; INT_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "CW" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two-sided regularity at the fixed ordinary places                     *)
(* ------------------------------------------------------------------------- *)

(* The statement: that of the term x0nq_fixed_ord_statement with one more    *)
(* antecedent, the order law at the places fixed by the square of Frobenius. *)
let x0nq_fixed_ord_order_law_statement =
  let vs,body = strip_forall x0nq_fixed_ord_statement in
  let ant,con = dest_imp body in
  let ol = rand(snd(strip_forall(concl X0NQ_ORDER_LAW_FIXED))) in
  list_mk_forall(vs,mk_imp(mk_conj(ant,ol),con));;

(* The abstract lemma at the two rings of a tuple, the residues read in the  *)
(* function field over k, the orders at u and at Frobenius u, the functions  *)
(* regular on the fibre over u, the modular unit and its image.              *)
let m4b_fo_inst =
  REWRITE_RULE[]
   (ISPECL
     [`w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
         `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `\x:((1->num)->B)#((1->num)->B)->bool.
          (iota:(((1->num)->C)#((1->num)->C)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r1:(((1->num)->B)#((1->num)->B)->bool) ->
          (((1->num)->C)#((1->num)->C)->bool)) x)`;
      `\x:((1->num)->B)#((1->num)->B)->bool.
          (iota:(((1->num)->C)#((1->num)->C)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r2:(((1->num)->B)#((1->num)->B)->bool) ->
          (((1->num)->C)#((1->num)->C)->bool)) x)`;
      `ring_add (modular_function_field_bar (k0:B ring) hq (N * q))`; `ring_add
          (x0_function_field (k:A ring) N)`; `ring_0 (x0_function_field (k:A
          ring) N)`;
      `ring_carrier (x0_function_field (k:A ring) N)`;
      `curve_ord (x0_function_field (k:A ring) N)
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `curve_ord (x0_function_field (k:A ring) N) (frob_on_places_geom_level
          (k:A ring) q N (u:(((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `\x:((1->num)->B)#((1->num)->B)->bool. x IN
          ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
                !W. curve_place (k0:B ring,modular_function_field_bar (k0:B
                    ring) hq (N * q)) (laurent_const k0) W /\
                    place_spec_reduce_fst k0 hq N q
                        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                        ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
                        (u:(((1->num)->A)#((1->num)->A)->bool)->bool)
                    ==> x IN W`;
      `laurent_coeffmap (rational_field,k0:B ring) hq (modular_unit_series q)`;
      `atkin_lehner_bar (k0:B ring) hq N q
        (laurent_coeffmap (rational_field,k0) hq (modular_unit_series q))`]
     TWO_SIDED_REGULARITY_OF_SUM_LAW);;

(* The first steps of the proof below: the field k is algebraically closed,  *)
(* the unit, Frobenius u, the orders of the first residue of the unit, the   *)
(* residues of the tuple.                                                    *)
let M4B_FO_SETUP_TAC uq =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  M4_HAVE(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    X0NQ_RESIDUE_MAP_KERNEL) THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IS_AFFINE_GEOM_PLACE]) THEN
  MP_TAC(INST [uq,`u:((1->num)->B)#((1->num)->B)->bool`] (SPEC_ALL
      X0NQ_TUPLE_MODULAR_UNIT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) (0--10))) THEN
  M4_HAVE(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  M4_HAVE(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  SUBGOAL_THEN
   `~(frob_on_places_geom_level (k:A ring) q N
       (u:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                   `frob_on_places_geom_level (k:A ring) q N
                       (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
      SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  M4_HAVE(INST [uq,`f:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO)) THEN
  M4_HAVE(INST [uq,`f:((1->num)->B)#((1->num)->B)->bool`;
                `frob_on_places_geom_level (k:A ring) q N
                    (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`,
                `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    (SPEC_ALL X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO)) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_IOTA_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    ASSUME_TAC(el 6 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 ths))))
    THEN
    ASSUME_TAC(el 6 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING
      (el 5 ths)))));;

(* The hypotheses of the instance that are not among the facts of the setup: *)
(* the functions regular on the fibre are closed under addition; the sum of  *)
(* the two orders is the coefficient at u of the image of the divisor, which *)
(* is not negative for a function regular on the fibre.                      *)
let M4B_FO_HYPS_TAC hs =
  SUBGOAL_THEN (el 2 hs) ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 3 hs) ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~((r1:(((1->num)->B)#((1->num)->B)->bool) ->
         (((1->num)->C)#((1->num)->C)->bool)) x = ring_0(x0_function_field_full
         (kr:C ring) N)) /\ ~((r2:(((1->num)->B)#((1->num)->B)->bool) ->
         (((1->num)->C)#((1->num)->C)->bool)) x = ring_0(x0_function_field_full
         (kr:C ring) N))`
    STRIP_ASSUME_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x = ring_0(modular_function_field_bar (k0:B ring) hq (N *
        q)))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
    ASM_REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` STRIP_ASSUME_TAC)
        THEN
    REMOVE_THEN "OL" (MP_TAC o
      SPECL [`x:((1->num)->B)#((1->num)->B)->bool`;
          `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
          `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
      GEN_REWRITE_RULE I [PROLONG_TUPLE_ORDER_LAW_FIXED]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
         `laurent_const (k0:B ring)`;
      `place_spec_reduce_fst (k0:B ring) hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
          `x:((1->num)->B)#((1->num)->B)->bool`;
          `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     CURVE_DIVISOR_IMAGE_COEFF_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 6 hs) ASSUME_TAC THENL
   [SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN (el 7 hs) ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_ORD_ADD_POS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 8 hs) ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_ORD_ADD_POS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The orders of the two residues of a common integer f at an ordinary       *)
(* affine place u fixed by the square of Frobenius are not negative when f   *)
(* is regular at the places over u, for a tuple with the order law at the    *)
(* fixed places. (The statement x0nq_fixed_ord_statement, for a place        *)
(* specialization that reduces divisors, with the order law as one more      *)
(* antecedent.)                                                              *)
let X0NQ_FIXED_ORD_OF_ORDER_LAW = prove
 (x0nq_fixed_ord_order_law_statement,
  let hs = conjuncts(lhand(concl m4b_fo_inst)) in
  let uq =
   `laurent_coeffmap (rational_field,k0:B ring) hq (modular_unit_series q)` in
  let regf = subst [`f:((1->num)->B)#((1->num)->B)->bool`,uq] (el 12 hs) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "OL")) THEN
  FIRST_X_ASSUM(LABEL_TAC "REG" o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "U")) THEN
  M4B_FO_SETUP_TAC uq THEN
  SUBGOAL_THEN (el 12 hs) ASSUME_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(INST [uq,`u:((1->num)->B)#((1->num)->B)->bool`]
      (SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_OVER_AFFINE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN (el 19 hs) ASSUME_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(INST [uq,`u:((1->num)->B)#((1->num)->B)->bool`]
      (SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_OVER_AFFINE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN regf ASSUME_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
        q)`; `laurent_const (k0:B ring)`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                       `f:((1->num)->B)#((1->num)->B)->bool`]
                       CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  M4B_FO_HYPS_TAC hs THEN
  MP_TAC m4b_fo_inst THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_SIMP_TAC[]);;

the_interface := mg_x0model_fixedord_saved_interface;;
type_invention_error := mg_x0model_fixedord_saved_tie;;
