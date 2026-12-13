(* ========================================================================= *)
(* The Velu isogeny phi_G : E -> E/G of a finite subgroup G.                 *)
(*                                                                           *)
(* Over an algebraically closed field, for a finite subgroup G of E,         *)
(* phi_G (ec_velu_map) sends G to O and any other point P to                 *)
(* (X_G(P), Y_G(P)), where X_G(P) = x(P) + sum over Q in G - {O} of          *)
(* (x(P + Q) - x(Q)) and Y_G(P) likewise (ec_velu_px, ec_velu_py); these are *)
(* the values at P of Velu's functions (VELU_MAP_VALUES).                    *)
(* - phi_G maps E to E/G, is odd, is constant on the cosets of G and has     *)
(*   kernel G (VELU_MAP_CURVE, VELU_MAP_NEG, VELU_MAP_INVARIANT,             *)
(*   VELU_MAP_KERNEL).                                                       *)
(* - It is a surjective group homomorphism E -> E/G (VELU_MAP_HOM,           *)
(*   VELU_MAP_SURJECTIVE) whose fibres are the cosets of G                   *)
(*   (VELU_MAP_FIBRES), so E/G is the quotient group (VELU_QUOTIENT).        *)
(*                                                                           *)
(* The homomorphism property:                                                *)
(* - G-invariant functions with poles of order at most 3 on G are            *)
(*   combinations of 1, X_G and Y_G (VELU_SPAN, from the Laurent expansion   *)
(*   at O and the key lemma of velu.ml);                                     *)
(* - for the line through p and r, the product of its translates by G is     *)
(*   such a combination, so phi_G(p), phi_G(r) and phi_G(-(p + r)) are       *)
(*   collinear on E/G and add up to O when distinct (EC_LINE_SUM);           *)
(* - that gives additivity for all but finitely many p                       *)
(*   (VELU_MAP_ADD_COFINITE), and the cocycle identity of                    *)
(*   phi(p + r) - phi(p) - phi(r) with an auxiliary point extends it to      *)
(*   all pairs.                                                              *)
(* Orders and values at points are linked by EC_FAT_FORD.                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/velu.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_veluiso_iface = !the_interface;;
let ellport_veluiso_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Velu isogeny, pointwise.                                              *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* phi_G(P) = (X_G(P), Y_G(P)) for P outside G and O on G, with             *)
(* X_G(P) = x(P) + sum over Q in G - {O} of (x(P + Q) - x(Q)), Y_G likewise. *)

let ec_velu_px = define
 `ec_velu_px(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) p =
        ring_add f (FST(ec_coords p))
         (ring_sum f (g DELETE NONE)
           (\q. ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                           (FST(ec_coords q))))`;;

let ec_velu_py = define
 `ec_velu_py(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) p =
        ring_add f (SND(ec_coords p))
         (ring_sum f (g DELETE NONE)
           (\q. ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                           (SND(ec_coords q))))`;;

let ec_velu_map = define
 `ec_velu_map(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) p =
        if p IN g then NONE
        else SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g p,
                  ec_velu_py(f,a1,a2,a3,a4,a6) g p)`;;

(* ------------------------------------------------------------------------- *)
(* Values of translates and of X_G, Y_G; basic properties of phi_G.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Values of finite sums and of translates of x and y.                       *)
(* ------------------------------------------------------------------------- *)

let VMA_FAT_SUM = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A (z:K->ecL) c s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ FINITE s /\
        (!i. i IN s ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (z i) (c i))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) s z) (ring_sum f s c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `!i:K. i IN s ==> ec_fat(f,a1,a2,a3,a4,a6) (x0:A,y0) (z i) (c i)` THEN
  UNDISCH_TAC `FINITE(s:K->bool)` THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_FAT_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ith -> DISCH_THEN(fun th ->
    MP_TAC(MP ith (CONJUNCT2 th)) THEN ASSUME_TAC(CONJUNCT1 th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `(z:K->ecL) i`; `(c:K->A) i`]
    EC_FAT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[]);;

(* Translates of affine points not in g, and their coordinates.            *)

let VMA_ADD_NOT_IN = prove
 (`!f a1 a2 a3 a4 a6:A g p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\ q IN g
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q) /\
            ~(ec_add(f,a1,a2,a3,a4,a6) p q IN g) /\
            ~(ec_add(f,a1,a2,a3,a4,a6) p q = NONE) /\
            ~(p = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (q:(A#A)option)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_add(f,a1,a2,a3,a4,a6) p q IN (g:(A#A)option->bool))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let VMA_X_DIFF = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0 q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g) /\
        q IN g /\ ~(q = NONE)
        ==> ~(x0 = FST(ec_coords q))`,
  REPLICATE_TAC 9 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`; `SOME(x:A,y:A)`]
    VMA_ADD_NOT_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y0:A`; `y:A`] EC_CURVE_SAME_X) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[EC_ADD_EQ_NONE]]);;

(* The values of tau_q x and tau_q y at an affine point (x0,y0) with        *)
(* x0 <> x(q): the coordinates of (x0,y0) + q by the chord formula.         *)

let VELU_FTRANS_VALUES = prove
 (`!f a1 a2 a3 a4 a6:A q x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\ ~(q = NONE) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(x0 = FST(ec_coords q))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_ftrans(f,a1,a2,a3,a4,a6) q
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
              (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) q))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_ftrans(f,a1,a2,a3,a4,a6) q
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
              (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) q)))`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `x0:A`; `y0:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
    (x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub f x x0 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y))
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))`]
   EC_FTRANS_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_coords] THEN CONJ_TAC THEN EC_FAT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values X_G(P) and Y_G(P).                                             *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_VALUES = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                  (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (ec_velu_y(f,a1,a2,a3,a4,a6) g)
                  (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:(A#A)option. q IN g DELETE NONE
        ==> ec_fat(f:A ring,a1,a2,a3,a4,a6) (x0,y0)
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_ftrans(f,a1,a2,a3,a4,a6) q
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_const f (FST(ec_coords q)))))
              (ring_sub f
                (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) q)))
                (FST(ec_coords q))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_ftrans(f,a1,a2,a3,a4,a6) q
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_const f (SND(ec_coords q)))))
              (ring_sub f
                (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) q)))
                (SND(ec_coords q)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (q:(A#A)option)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`] VIN_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] VIN_COORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x0:A`; `y0:A`; `q:(A#A)option`]
      VMA_X_DIFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `x0:A`; `y0:A`] VELU_FTRANS_VALUES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC EC_FAT_SUB THEN
    ASM_SIMP_TAC[EC_FAT_FCOEFF];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_x; ec_velu_y; ec_velu_px; ec_velu_py; ec_coords;
              FST; SND] THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VMA_FAT_SUM THEN ASM_SIMP_TAC[FINITE_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* phi_G(P) is on E/G, and the kernel of phi_G.                              *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[ec_velu_map; ec_velu; ec_curve];
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[ec_velu_map; ec_velu] THEN COND_CASES_TAC THEN
  REWRITE_TAC[ec_curve] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A))`]
    EC_FAT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A))`]
    EC_FAT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_a4(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_EQUATION) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    ACCEPT_TAC(EC_FAT_EQ_RULE (map snd asl) (last(CONJUNCTS th))))));;

let VELU_MAP_KERNEL = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> (ec_velu_map(f,a1,a2,a3,a4,a6) g p = NONE <=> p IN g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_velu_map] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* phi_G is constant on cosets of g.                                         *)
(* ------------------------------------------------------------------------- *)

(* The subgroup facts of VIN_GROUP without its cancellation rule           *)
(* p + r IN g ==> p IN g, whose conclusion p IN g is a bare pattern.       *)

let VMA_GROUP_TAC : tactic =
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))));;

(* u(P) + sum over g - {O} of (u(P + q) - u(q)) as a difference of sums,  *)
(* for P not in g and a coordinate function u.                             *)

let VMA_SPLIT = prove
 (`!f a1 a2 a3 a4 a6:A g p (u:A#A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> u(x,y) IN ring_carrier f)
        ==> ring_add f (u(ec_coords p))
             (ring_sum f (g DELETE NONE)
               (\q. ring_sub f (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                               (u(ec_coords q)))) =
            ring_sub f
             (ring_sum f g (\q. u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q))))
             (ring_sum f (g DELETE NONE) (\q. u(ec_coords q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN VMA_GROUP_TAC THEN
  SUBGOAL_THEN
   `!q. ec_curve(f,a1,a2,a3,a4,a6) q /\ ~(q = NONE)
        ==> (u:A#A->A)(ec_coords q) IN ring_carrier f`
  (LABEL_TAC "u") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                ec_coords; ec_curve] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `g:(A#A)option->bool`; `NONE:(A#A)option`;
                 `\q. (u:A#A->A)(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q))`;
                 `\q. (u:A#A->A)(ec_coords q)`;
                 `(u:A#A->A)(ec_coords p)`] VIN_RING_SUM_SPLIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ec_add] THEN CONJ_TAC THEN
  X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
  USE_THEN "u" MATCH_MP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
      VMA_ADD_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* Reindexing a sum over g along r |-> q + r.                              *)

let VMA_SHIFT = prove
 (`!f a1 a2 a3 a4 a6:A g p q (u:A#A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ q IN g
        ==> ring_sum f g
              (\r. u(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                 (ec_add(f,a1,a2,a3,a4,a6) p q) r))) =
            ring_sum f g (\r. u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN VMA_GROUP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\r. ec_add(f:A ring,a1,a2,a3,a4,a6) q r`;
    `\r. ec_add(f:A ring,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) q) r`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EC_ADD_ASSOC THEN
  ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular]);;

let VMA_COORD_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A g p q (u:A#A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\ q IN g /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> u(x,y) IN ring_carrier f)
        ==> ring_add f (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
             (ring_sum f (g DELETE NONE)
               (\r. ring_sub f
                     (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                    (ec_add(f,a1,a2,a3,a4,a6) p q) r)))
                     (u(ec_coords r)))) =
            ring_add f (u(ec_coords p))
             (ring_sum f (g DELETE NONE)
               (\r. ring_sub f (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)))
                               (u(ec_coords r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
    VMA_ADD_NOT_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `u:A#A->A`]
    VMA_SPLIT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p q`; `u:A#A->A`]
    VMA_SPLIT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`;
                 `u:A#A->A`] VMA_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let VELU_MAP_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A g p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ q IN g
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p q) =
            ec_velu_map(f,a1,a2,a3,a4,a6) g p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  VMA_GROUP_TAC THEN REWRITE_TAC[ec_velu_map] THEN
  ASM_CASES_TAC `(p:(A#A)option) IN g` THENL
   [SUBGOAL_THEN `ec_add(f,a1,a2,a3,a4,a6) p q IN (g:(A#A)option->bool)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
    VMA_ADD_NOT_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; ec_velu_px; ec_velu_py] THEN
  CONJ_TAC THEN MATCH_MP_TAC VMA_COORD_INVARIANT THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Negation: coordinates, reindexing along q |-> -q.                         *)
(* ------------------------------------------------------------------------- *)

let VMA_NEG_COORDS = prove
 (`!f a1 a2 a3 a4 a6:A q.
        ~(q = NONE)
        ==> ~(ec_neg(f,a1,a2,a3,a4,a6) q = NONE) /\
            FST(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) q)) = FST(ec_coords q) /\
            SND(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) q)) =
            ring_neg f (ring_add f (SND(ec_coords q))
                         (ring_add f (ring_mul f a1 (FST(ec_coords q))) a3))`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_neg; ec_coords]);;

let VMA_NEG_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)
              (ec_neg(f,a1,a2,a3,a4,a6) q) =
            ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_neg(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_add(f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `p:(A#A)option`; `q:(A#A)option`] GROUP_INV_MUL) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EC_ADD_SYM THEN ASM_SIMP_TAC[EC_CURVE_NEG]);;

let VMA_NEG_REINDEX = prove
 (`!f a1 a2 a3 a4 a6:A g (h:(A#A)option->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6)
        ==> ring_sum f (g DELETE NONE) h =
            ring_sum f (g DELETE NONE) (\r. h(ec_neg(f,a1,a2,a3,a4,a6) r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN VMA_GROUP_TAC THEN
  SUBGOAL_THEN
   `!r:(A#A)option. r IN g DELETE NONE
        ==> ec_neg(f:A ring,a1,a2,a3,a4,a6) r IN g DELETE NONE /\
            ec_neg(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) r) = r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[VMA_NEG_COORDS];
      MATCH_MP_TAC EC_NEG_NEG THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`ec_neg(f:A ring,a1,a2,a3,a4,a6)`; `ec_neg(f:A ring,a1,a2,a3,a4,a6)`] THEN
  ASM_SIMP_TAC[]);;

let VMA_SUM_LIN = prove
 (`!r s (a:K->A) b c.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> a i IN ring_carrier r /\ b i IN ring_carrier r)
        ==> ring_sum r s
              (\i. ring_sub r (ring_neg r (a i)) (ring_mul r c (b i))) =
            ring_sub r (ring_neg r (ring_sum r s a))
                       (ring_mul r c (ring_sum r s b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\i. ring_neg r ((a:K->A) i)`;
                 `\i. ring_mul r c ((b:K->A) i)`; `s:K->bool`]
    RING_SUM_SUB) THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_NEG; RING_SUM_LMUL]);;

let VMA_NEG_DIFF = prove
 (`!f a1 a3 x1 y1 x y:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_sub f
             (ring_neg f (ring_add f y1 (ring_add f (ring_mul f a1 x1) a3)))
             (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) =
            ring_sub f (ring_neg f (ring_sub f y1 y))
                       (ring_mul f a1 (ring_sub f x1 x))`,
  RING_TAC);;

let VMA_NEG_FINAL = prove
 (`!f a1 a3 x0 y0 sx sy:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        sx IN ring_carrier f /\ sy IN ring_carrier f
        ==> ring_add f
             (ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x0) a3)))
             (ring_sub f (ring_neg f sy) (ring_mul f a1 sx)) =
            ring_neg f (ring_add f (ring_add f y0 sy)
                         (ring_add f (ring_mul f a1 (ring_add f x0 sx)) a3))`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* phi_G is odd.                                                             *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_NEG = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_neg(f,a1,a2,a3,a4,a6) p) =
            ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                  (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  VMA_GROUP_TAC THEN REWRITE_TAC[ec_velu_map; ec_velu] THEN
  SUBGOAL_THEN
   `ec_neg(f,a1,a2,a3,a4,a6) p IN g <=> (p:(A#A)option) IN g`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `p:(A#A)option`] EC_NEG_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_neg] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] VMA_NEG_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] VIN_COORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!r. r IN g DELETE NONE
        ==> FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                            (ec_neg(f,a1,a2,a3,a4,a6) p)
                            (ec_neg(f,a1,a2,a3,a4,a6) r))) =
            FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)) /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                            (ec_neg(f,a1,a2,a3,a4,a6) p)
                            (ec_neg(f,a1,a2,a3,a4,a6) r))) =
            ring_neg f
             (ring_add f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)))
               (ring_add f
                 (ring_mul f a1 (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r))))
                 a3)) /\
            FST(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) r)) = FST(ec_coords r) /\
            SND(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) r)) =
            ring_neg f (ring_add f (SND(ec_coords r))
                         (ring_add f (ring_mul f a1 (FST(ec_coords r))) a3)) /\
            FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)) IN ring_carrier f /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)) IN ring_carrier f /\
            FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords(r:(A#A)option)) IN ring_carrier f`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `r:(A#A)option` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (r:(A#A)option)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `r:(A#A)option`] VMA_NEG_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `r:(A#A)option`]
      VMA_ADD_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(f:A ring,a1,a2,a3,a4,a6) p r`] VIN_COORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] VIN_COORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(f:A ring,a1,a2,a3,a4,a6) p r`] VMA_NEG_COORDS) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r:(A#A)option`] VMA_NEG_COORDS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_px; ec_velu_py] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum f (g DELETE NONE)
     (\q. ring_sub f
           (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                            (ec_neg(f,a1,a2,a3,a4,a6) p) q)))
           (FST(ec_coords q))) =
    ring_sum f (g DELETE NONE)
     (\q. ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                     (FST(ec_coords (q:(A#A)option))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `\q. ring_sub f
                         (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                          (ec_neg(f,a1,a2,a3,a4,a6) p) q)))
                         (FST(ec_coords (q:(A#A)option))):A`]
      VMA_NEG_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `r:(A#A)option` THEN
    DISCH_THEN(fun th ->
      USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum f (g DELETE NONE)
     (\q. ring_sub f
           (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                            (ec_neg(f,a1,a2,a3,a4,a6) p) q)))
           (SND(ec_coords q))) =
    ring_sub f
     (ring_neg f (ring_sum f (g DELETE NONE)
       (\q. ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                       (SND(ec_coords (q:(A#A)option))))))
     (ring_mul f a1 (ring_sum f (g DELETE NONE)
       (\q. ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                       (FST(ec_coords (q:(A#A)option))))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `\q. ring_sub f
                         (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                          (ec_neg(f,a1,a2,a3,a4,a6) p) q)))
                         (SND(ec_coords (q:(A#A)option))):A`]
      VMA_NEG_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `g DELETE (NONE:(A#A)option)`;
      `\q. ring_sub f (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                      (SND(ec_coords (q:(A#A)option))):A`;
      `\q. ring_sub f (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                      (FST(ec_coords (q:(A#A)option))):A`;
      `a1:A`] VMA_SUM_LIN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DELETE; RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `r:(A#A)option` THEN
    DISCH_THEN(fun th ->
      USE_THEN "pt" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[VMA_NEG_DIFF];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VMA_NEG_FINAL THEN
  ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Orders and values; fibres of phi_G at generic points; the                 *)
(* exceptional points.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Orders versus values: a nonzero function with a value at an affine point  *)
(* is regular there, and vanishes there exactly when its order is positive.  *)
(* ------------------------------------------------------------------------- *)

let EC_FAT_FORD = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0 z c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) z /\
            (c = ring_0 f <=>
             &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(y0:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (c:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:((1->num)->A)#((1->num)->A)`
     (X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(h = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ec_eval f (x0:A,y0)
                   (ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) =
                   ring_0 f)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(g = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
        (ec_fembed(f,a1,a2,a3,a4,a6) h) =
      ec_fembed(f:A ring,a1,a2,a3,a4,a6)
        (ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> rand(concl th) = `ec_fembed(f:A ring,a1,a2,a3,a4,a6)` &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "ring_homomorphism")) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x0:A,y0:A)`; `z:ecL`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) h`] EC_FORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `g:((1->num)->A)#((1->num)->A)`]
    EC_FORD_EMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `h:((1->num)->A)#((1->num)->A)`]
    EC_FORD_EMBED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c = ring_0 f <=> ec_eval f (x0:A,y0) g = ring_0 f`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
      check (fun th -> rand(concl th) = `ec_eval f (x0:A,y0) g`)) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; EC_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 <= ec_ford(f,a1,a2,a3,a4,a6) (SOME (x0,y0))
           (ec_fembed (f:A ring,a1,a2,a3,a4,a6) g)`;
    `ec_ford(f,a1,a2,a3,a4,a6) (SOME (x0,y0))
       (ec_fembed (f:A ring,a1,a2,a3,a4,a6) g) = &0 <=>
     ~(ec_eval f (x0:A,y0) g = ring_0 f)`] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ec_eval f (x0:A,y0) g = ring_0 f` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Counting: an integer function d of finite support and sum 0, with d = -2  *)
(* on a finite set g, d >= 0 elsewhere and d >= 1 on two disjoint injective  *)
(* images of g, is positive only on those images.                            *)
(* ------------------------------------------------------------------------- *)

let VMB_COUNT = prove
 (`!(d:B->int) (g:B->bool) (h1:B->B) (h2:B->B) x.
        FINITE g /\ FINITE {p | ~(d p = &0)} /\
        isum {p | ~(d p = &0)} d = &0 /\
        (!q. q IN g ==> d q = --(&2)) /\
        (!p. ~(p IN g) ==> &0 <= d p) /\
        (!q. q IN g ==> &1 <= d(h1 q) /\ &1 <= d(h2 q)) /\
        (!q q'. q IN g /\ q' IN g /\ h1 q = h1 q' ==> q = q') /\
        (!q q'. q IN g /\ q' IN g /\ h2 q = h2 q' ==> q = q') /\
        (!q q'. q IN g /\ q' IN g ==> ~(h1 q = h2 q')) /\
        &0 < d x
        ==> ?q. q IN g /\ (x = h1 q \/ x = h2 q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i2") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dj") ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `Z = {p | ~((d:B->int) p = &0)}` THEN
  ABBREV_TAC `C1 = IMAGE (h1:B->B) g` THEN
  ABBREV_TAC `C2 = IMAGE (h2:B->B) g` THEN
  SUBGOAL_THEN `FINITE(C1:B->bool) /\ FINITE(C2:B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C1"; "C2"] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum ((g UNION C1) UNION (C2 UNION {x:B})) (d:B->int) <= isum Z d`
  MP_TAC THENL
   [MATCH_MP_TAC ISUM_SUBSET THEN
    ASM_REWRITE_TAC[FINITE_UNION; FINITE_SING] THEN
    EXPAND_TAC "Z" THEN
    REWRITE_TAC[IN_DIFF; IN_UNION; IN_ELIM_THM; IN_SING; DE_MORGAN_THM] THEN
    CONJ_TAC THENL [MESON_TAC[INT_LE_REFL]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN USE_THEN "pos" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~((x:B) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "g" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < (d:B->int) x` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:B. y IN C1 ==> ~(y IN g) /\ &1 <= (d:B->int) y) /\
    (!y:B. y IN C2 ==> ~(y IN g) /\ &1 <= (d:B->int) y)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C1"; "C2"] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    X_GEN_TAC `q:B` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `q:B`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "g" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((x:B) IN C1) /\ ~((x:B) IN C2) /\ (!y:B. y IN C1 ==> ~(y IN C2))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C1"; "C2"] THEN REWRITE_TAC[IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[];
      USE_THEN "dj" MP_TAC THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:B->int`; `g UNION C1:B->bool`; `C2 UNION {x:B}`]
    ISUM_UNION) THEN
  MP_TAC(ISPECL [`d:B->int`; `g:B->bool`; `C1:B->bool`] ISUM_UNION) THEN
  MP_TAC(ISPECL [`d:B->int`; `C2:B->bool`; `{x:B}`] ISUM_UNION) THEN
  ASM_REWRITE_TAC[FINITE_UNION; FINITE_SING; DISJOINT; EXTENSION; IN_INTER;
                  IN_UNION; IN_SING; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ISUM_SING] THEN
  SUBGOAL_THEN `isum g (d:B->int) = &(CARD(g:B->bool)) * --(&2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM ISUM_CONST] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[] THEN USE_THEN "g" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(g:B->bool)) * &1 <= isum C1 (d:B->int) /\
    &(CARD(g:B->bool)) * &1 <= isum C2 (d:B->int)`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C1"; "C2"] THEN
    MP_TAC(ISPECL [`h1:B->B`; `d:B->int`; `g:B->bool`] ISUM_IMAGE) THEN
    MP_TAC(ISPECL [`h2:B->B`; `d:B->int`; `g:B->bool`] ISUM_IMAGE) THEN
    ANTS_TAC THENL [USE_THEN "i2" MATCH_ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [USE_THEN "i1" MATCH_ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM ISUM_CONST] THEN
    CONJ_TAC THEN MATCH_MP_TAC ISUM_LE THEN ASM_REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[];
    UNDISCH_TAC `&0 < (d:B->int) x` THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* X_G minus a constant: nonzero, of order -2 on g, regular outside g.       *)
(* ------------------------------------------------------------------------- *)

let VMB_XMINUS = prove
 (`!f a1 a2 a3 a4 a6:A g c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        c IN ring_carrier f
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_velu_x(f,a1,a2,a3,a4,a6) g)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!q. q IN g
                 ==> ec_ford(f,a1,a2,a3,a4,a6) q
                       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) =
                     --(&2)) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                 ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                       (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_sub] THEN
  ABBREV_TAC `X = ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g` THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))))`
  (LABEL_TAC "w") THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC VEQ_OB_NEG THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`] VEQ_OB_CONST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `W = ring_neg (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))` THEN
  SUBGOAL_THEN
   `!q. q IN g
        ==> ~(ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) X W =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) q
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) X W) = --(&2)`
  (LABEL_TAC "g") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`] VELU_ORD) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    USE_THEN "w" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `X:ecL`; `W:ecL`] VIN_FORD_ADD_DOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "w" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
  REWRITE_TAC[CONJUNCT1 ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  USE_THEN "w" (MP_TAC o SPEC `p:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `&0:int`; `X:ecL`; `W:ecL`]
    VIN_FORD_GE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) X W =
                  ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cosets p + g and -p + g of a subgroup g, for p outside g: injective   *)
(* translations, outside g, and disjoint unless 2p is in g.                  *)
(* ------------------------------------------------------------------------- *)

let VMB_GROUP_COSETS = prove
 (`!G (g:A->bool) p.
        g subgroup_of G /\ p IN group_carrier G /\ ~(p IN g)
        ==> group_inv G p IN group_carrier G /\ ~(group_inv G p IN g) /\
            (!q. q IN g
                 ==> group_mul G p q IN group_carrier G /\
                     ~(group_mul G p q IN g) /\
                     group_mul G (group_inv G p) q IN group_carrier G /\
                     ~(group_mul G (group_inv G p) q IN g)) /\
            (!q q'. q IN g /\ q' IN g /\ group_mul G p q = group_mul G p q'
                    ==> q = q') /\
            (!q q'. q IN g /\ q' IN g /\
                    group_mul G (group_inv G p) q =
                    group_mul G (group_inv G p) q'
                    ==> q = q') /\
            (!q q'. q IN g /\ q' IN g /\
                    group_mul G p q = group_mul G (group_inv G p) q'
                    ==> group_pow G p 2 IN g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!q:A. q IN g ==> q IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_inv G (p:A) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p:A) IN g)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `p:A = group_inv G (group_inv G p)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A q. x IN group_carrier G /\ ~(x IN g) /\ q IN g
            ==> ~(group_mul G x q IN g)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:A) IN g)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:A = group_mul G (group_mul G x q) (group_inv G q)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`; `q':A`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`G:A group`; `group_inv G p:A`; `q:A`; `q':A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (p:A) 2 = group_mul G q' (group_inv G q)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2] THEN
    MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`; `q':A`] (GROUP_RULE
     `group_mul (G:A group) p q = group_mul G (group_inv G p) q' <=>
      group_mul G p p = group_mul G q' (group_inv G q)`)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]]);;

let VMB_EC_COSETS = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) /\
            ~(ec_neg(f,a1,a2,a3,a4,a6) p IN g) /\
            (!q. q IN g
                 ==> ec_curve(f,a1,a2,a3,a4,a6)
                       (ec_add(f,a1,a2,a3,a4,a6) p q) /\
                     ~(ec_add(f,a1,a2,a3,a4,a6) p q IN g) /\
                     ec_curve(f,a1,a2,a3,a4,a6)
                       (ec_add(f,a1,a2,a3,a4,a6)
                          (ec_neg(f,a1,a2,a3,a4,a6) p) q) /\
                     ~(ec_add(f,a1,a2,a3,a4,a6)
                         (ec_neg(f,a1,a2,a3,a4,a6) p) q IN g)) /\
            (!q q'. q IN g /\ q' IN g /\
                    ec_add(f,a1,a2,a3,a4,a6) p q =
                    ec_add(f,a1,a2,a3,a4,a6) p q'
                    ==> q = q') /\
            (!q q'. q IN g /\ q' IN g /\
                    ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) q =
                    ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) q'
                    ==> q = q') /\
            (!q q'. q IN g /\ q' IN g /\
                    ec_add(f,a1,a2,a3,a4,a6) p q =
                    ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) q'
                    ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 IN g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_neg(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_add(f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
                 `p:(A#A)option`] VMB_GROUP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of X_G - c at an affine point outside g; it vanishes there      *)
(* exactly when the order is positive.                                       *)
(* ------------------------------------------------------------------------- *)

let VMB_XMINUS_AT = prove
 (`!f a1 a2 a3 a4 a6:A g c x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        c IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)))
              (ring_sub f (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))) c) /\
            (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = c <=>
             &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                    (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> is_comb(concl th) &&
                     rand(concl th) = `SOME(x0:A,y0:A)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `c:A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `poly_const (f:A ring) c:(1->num)->A`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_FAT_SUB THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN
                ring_carrier f` ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_coords] THEN ASM_SIMP_TAC[RING_ADD; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`;
                 `ring_sub f (ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g
                                (SOME(x0,y0))) c`] EC_FAT_FORD) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* phi_G on the cosets p + g and -p + g, from invariance and oddness.        *)
(* ------------------------------------------------------------------------- *)

let VMB_MAP_COSETS = prove
 (`!f a1 a2 a3 a4 a6:A g p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\ q IN g
        ==> ec_velu_px(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p q) =
            ec_velu_px(f,a1,a2,a3,a4,a6) g p /\
            ec_velu_px(f,a1,a2,a3,a4,a6) g
              (ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) q) =
            ec_velu_px(f,a1,a2,a3,a4,a6) g p /\
            ec_velu_py(f,a1,a2,a3,a4,a6) g
              (ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) q) =
            ring_neg f (ring_add f (ec_velu_py(f,a1,a2,a3,a4,a6) g p)
                         (ring_add f
                           (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g p))
                           a3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VMB_EC_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `q:(A#A)option` o CONJUNCT1))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
    VELU_MAP_INVARIANT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`;
                 `q:(A#A)option`] VELU_MAP_INVARIANT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[ec_velu_map; ec_velu; ec_neg] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibres of X_G at a point p with p, 2p outside g: X_G(r) = X_G(p) for  *)
(* r outside g only on the cosets p + g and -p + g, since X_G - X_G(p) has   *)
(* poles of order 2 on g and so 2 #g zeros, counted with multiplicity.       *)
(* ------------------------------------------------------------------------- *)

let VMB_FIBRE_X = prove
 (`!f a1 a2 a3 a4 a6:A g p c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\
        ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 IN g) /\
        ec_velu_px(f,a1,a2,a3,a4,a6) g p = c
        ==> !r. ec_curve(f,a1,a2,a3,a4,a6) r /\ ~(r IN g) /\
                ec_velu_px(f,a1,a2,a3,a4,a6) g r = c
                ==> ?q. q IN g /\
                        (r = ec_add(f,a1,a2,a3,a4,a6) p q \/
                         r = ec_add(f,a1,a2,a3,a4,a6)
                               (ec_neg(f,a1,a2,a3,a4,a6) p) q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dbl") (LABEL_TAC "c")) THEN
  X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [USE_THEN "c" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`] VIN_COORDS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[ec_velu_px] THEN ASM_SIMP_TAC[RING_ADD; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `c:A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `U = ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "og") (LABEL_TAC "on")))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `U:ecL`] EC_FDIV_DIVISOR) THEN
  ASM_REWRITE_TAC[ec_divisor; ec_divdeg] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. ec_curve(f:A ring,a1,a2,a3,a4,a6) s /\ ~(s IN g) /\
        ec_velu_px(f,a1,a2,a3,a4,a6) g s = c
        ==> &0 < ec_fdiv(f,a1,a2,a3,a4,a6) U s`
  (LABEL_TAC "pos") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_fdiv] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `c:A`; `x0:A`; `y0:A`]
      VMB_XMINUS_AT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VMB_EC_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cos") (CONJUNCTS_THEN2 (LABEL_TAC "i1")
      (CONJUNCTS_THEN2 (LABEL_TAC "i2") (LABEL_TAC "dj")))))) THEN
  MP_TAC(ISPECL [`ec_fdiv(f:A ring,a1,a2,a3,a4,a6) U`; `g:(A#A)option->bool`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p)`; `r:(A#A)option`]
    VMB_COUNT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ec_fdiv];
    X_GEN_TAC `s:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_fdiv] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "cos" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
      VMB_MAP_COSETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[INT_ARITH `&1 <= x:int <=> &0 < x`] THEN
    CONJ_TAC THEN USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`q:(A#A)option`; `q':(A#A)option`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "dj" (MP_TAC o SPECL [`q:(A#A)option`; `q':(A#A)option`]) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre of phi_G through a generic point p is the coset p + g: on       *)
(* -p + g the values of Y_G are -Y_G(p) - a1 X_G(p) - a3, which differ from  *)
(* Y_G(p) when 2 Y_G(p) + a1 X_G(p) + a3 <> 0.                               *)
(* ------------------------------------------------------------------------- *)

let VMB_NEG_FIXED = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_neg r (ring_add r a b) = a
        ==> ring_add r (ring_mul r (ring_of_num r 2) a) b = ring_0 r`,
  RING_TAC);;

let VELU_MAP_FIBRE = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\
        ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 IN g) /\
        ~(ring_add f
              (ring_mul f (ring_of_num f 2)
                          (ec_velu_py(f,a1,a2,a3,a4,a6) g p))
              (ring_add f (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g p))
                          a3) = ring_0 f)
        ==> !p'. ec_curve(f,a1,a2,a3,a4,a6) p' /\
                 ec_velu_map(f,a1,a2,a3,a4,a6) g p' =
                 ec_velu_map(f,a1,a2,a3,a4,a6) g p
                 ==> ?q. q IN g /\ p' = ec_add(f,a1,a2,a3,a4,a6) p q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "V")) THEN
  X_GEN_TAC `p':(A#A)option` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `~((p':(A#A)option) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p':(A#A)option`]
      VELU_MAP_KERNEL) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`]
      VELU_MAP_KERNEL) THEN
    USE_THEN "eq" SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g p' =
    ec_velu_px(f,a1,a2,a3,a4,a6) g p /\
    ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g p' =
    ec_velu_py(f,a1,a2,a3,a4,a6) g p`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "eq" MP_TAC THEN
    ASM_REWRITE_TAC[ec_velu_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`;
                 `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g p`] VMB_FIBRE_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p':(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [EXISTS_TAC `q:(A#A)option` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `q:(A#A)option`]
    VMB_MAP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) =
    `p':(A#A)option`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "V" MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MATCH_MP_TAC VMB_NEG_FIXED THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] VIN_COORDS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g p IN ring_carrier f /\
    ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g p IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_velu_py] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    rator(rhs(concl th)) = `ring_neg (f:A ring)`)));;

(* ------------------------------------------------------------------------- *)
(* 2 Y_G + a1 X_G + a3 is a nonzero function: of order -3 at O, or -2 when   *)
(* 2 = 0 and a1 <> 0; when 2 = 0 and a1 = 0 it is a3, and Delta = a3^4.      *)
(* ------------------------------------------------------------------------- *)

let VMB_VFUN_NZ = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                (ec_velu_y(f,a1,a2,a3,a4,a6) g))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                  (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                 (ec_velu_y(f,a1,a2,a3,a4,a6) g))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                   (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) 2 =
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_of_num f 2))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FKAPPA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `2` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "inj"))))) THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_of_num f 2)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "in" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`] VEQ_OB_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CONJUNCT1 ec_curve]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `a1:A` th) THEN MP_TAC(SPEC `a3:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "k3") THEN DISCH_THEN(LABEL_TAC "k1") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `&0:int`; `--(&2):int`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
                 `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`] VEQ_OB_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 ec_curve; INT_LE_REFL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1"))] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `&0 + --(&2):int`; `&0:int`;
                 `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                   (ec_velu_x(f,a1,a2,a3,a4,a6) g)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`]
    VEQ_OB_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 ec_curve];
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2"))] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) = &0`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) =
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[];
        USE_THEN "inj" (fun th -> ASM_SIMP_TAC[th; RING_0])];
      MATCH_MP_TAC EC_FORD_CONST THEN ASM_REWRITE_TAC[CONJUNCT1 ec_curve]];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z. c IN ring_carrier f /\ ~(c = ring_0 f) /\
          z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
          ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
          ==> ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) z =
                ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
              ec_ford(f,a1,a2,a3,a4,a6) NONE
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) z) =
              ec_ford(f,a1,a2,a3,a4,a6) NONE z`
  (LABEL_TAC "mul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
                  ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_FKAPPA_CLAUSES) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `z:ecL`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN DISCH_THEN SUBST1_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_of_num f 2 = ring_0 (f:A ring)` THENL
   [ALL_TAC;
    REMOVE_THEN "mul" (MP_TAC o SPECL
     [`ring_of_num f 2:A`; `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (ring_of_num f 2)))
                      (ec_velu_y(f,a1,a2,a3,a4,a6) g)`;
                   `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                        (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))`]
      VIN_FORD_ADD_DOM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_MUL] THEN
    USE_THEN "b2" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
    INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_of_num f 2)) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO] THEN
  ASM_CASES_TAC `a1 = ring_0 (f:A ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO] THEN
    USE_THEN "nz" (MP_TAC o SPEC `a3:A`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VNS_CHAR2_DISC_A) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ];
    REMOVE_THEN "mul" (MP_TAC o SPECL
     [`a1:A`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                      (ec_velu_x(f,a1,a2,a3,a4,a6) g)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`]
      VIN_FORD_ADD_DOM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_MUL] THEN
    USE_THEN "k3" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Its value at an affine point outside g.                                   *)
(* ------------------------------------------------------------------------- *)

let VMB_VFUN_AT = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                 (ec_velu_y(f,a1,a2,a3,a4,a6) g))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                   (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))
             (ring_add f
               (ring_mul f (ring_of_num f 2)
                 (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
               (ring_add f
                 (ring_mul f a1
                   (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
                 a3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fat(f:A ring,a1,a2,a3,a4,a6) (x0,y0)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `poly_const (f:A ring) c:(1->num)->A`]
      EC_FAT_FPOLY) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST];
    ALL_TAC] THEN
  REPEAT(FIRST
   [MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC EC_FAT_OF_NUM THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The exceptional points: g, the points with 2p in g (inside E[2 #g]), and  *)
(* the zeros of 2 Y_G + a1 X_G + a3 outside g form a finite set.             *)
(* ------------------------------------------------------------------------- *)

let VMB_SUBGROUP_POW_CARD = prove
 (`!G (g:A->bool) x.
        g subgroup_of G /\ FINITE g /\ x IN g
        ==> group_pow G x (CARD g) = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (g:A->bool)`; `x:A`]
    GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED]);;

let VELU_MAP_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        (p IN g \/
                         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 IN g \/
                         ring_add f
              (ring_mul f (ring_of_num f 2)
                          (ec_velu_py(f,a1,a2,a3,a4,a6) g p))
              (ring_add f (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g p))
                          a3) = ring_0 f)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMB_VFUN_NZ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `W = ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
           (ec_velu_y(f,a1,a2,a3,a4,a6) g))
         (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
             (ec_velu_x(f,a1,a2,a3,a4,a6) g))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `g UNION
    {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (2 * CARD g) = NONE} UNION
    IMAGE SOME {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        ec_fat(f,a1,a2,a3,a4,a6) (x,y) W (ring_0 f)}` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `2 * CARD(g:(A#A)option->bool)`] EC_TORSION_CARD_LE) THEN
      ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; CARD_EQ_0] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; FORALL_OPTION_THM;
                FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN
    ASM_CASES_TAC `SOME(x0:A,y0:A) IN g` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `SOME(x0:A,y0:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
        ASM_REWRITE_TAC[IN];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL] THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `g:(A#A)option->bool`;
                     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6))
                        (SOME(x0,y0)) 2`] VMB_SUBGROUP_POW_CARD) THEN
      ASM_SIMP_TAC[EC_GROUP];
      DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; option_INJ;
                                 PAIR_EQ; IN_ELIM_PAIR_THM] THEN
      MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `x0:A`; `y0:A`] VMB_VFUN_AT) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Every fibre of phi_G is finite: the fibre of O is g, and the fibre of an  *)
(* affine point (x',y') lies in the zero set of X_G - x'.                    *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_FIBRE_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A g p'.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ec_velu_map(f,a1,a2,a3,a4,a6) g p = p'}`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `g:(A#A)option->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`]
      VELU_MAP_KERNEL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
        ec_velu_map(f,a1,a2,a3,a4,a6) g p = SOME(p1,p2)
        ==> ?x0 y0. p = SOME(x0,y0) /\
                    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                    ~(SOME(x0,y0) IN g) /\
                    ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = p1 /\
                    (p1:A) IN ring_carrier f`
  (LABEL_TAC "pt") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[ec_velu_map; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `p1:A`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
    ASM_SIMP_TAC[ec_velu_px; ec_coords; RING_ADD; RING_SUM];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p1:A) IN ring_carrier f` THENL
   [ALL_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(A#A)option->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p1:A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `U = ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f p1))` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE SOME {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        ec_fat(f,a1,a2,a3,a4,a6) (x,y) U (ring_0 f)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:(A#A)option` THEN
  DISCH_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `p:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; option_INJ; PAIR_EQ;
                  IN_ELIM_PAIR_THM] THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p1:A`; `x0:A`; `y0:A`]
    VMB_XMINUS_AT) THEN
  ASM_SIMP_TAC[RING_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* G-invariant functions with poles of order at most 3 on G.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Laurent coefficients: scalar multiples, orders and low coefficients.      *)
(* ------------------------------------------------------------------------- *)

let VMC_LAURENT_COEFF_CMUL = prove
 (`!(k:A ring) c w i.
        field k /\ c IN ring_carrier k /\ w IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i
              (ring_mul (laurent_field k) (laurent_embed k (poly_const k c))
                        w) =
            ring_mul k c (laurent_coeff k i w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN `poly_const k (c:A) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] LRF_T_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                 `laurent_embed k (s:(1->num)->A)`;
                 `laurent_embed k (poly_const k (c:A))`;
                 `ring_pow (laurent_field k) (laurent_t (k:A ring)) m`]
    LRF_MUL_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_embed k (poly_const k (c:A)))
      (laurent_embed k s) =
    laurent_embed k (poly_mul k (poly_const k c) s)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MATCH_MP_TAC COEFF_POLY_LMUL THEN
  UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
  SIMP_TAC[POWSER_RING; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

let VMC_LAURENT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),laurent_field f)
                             (ec_laurent(f,a1,a2,a3,a4,a6)) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_laurent(f,a1,a2,a3,a4,a6) z IN
                     ring_carrier(laurent_field f)) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> (ec_laurent(f,a1,a2,a3,a4,a6) z =
                      ring_0(laurent_field f) <=>
                      z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
            (!c. c IN ring_carrier f
                 ==> ec_laurent(f,a1,a2,a3,a4,a6)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     laurent_embed f (poly_const f c) /\
                     laurent_embed f (poly_const f c) IN
                     ring_carrier(laurent_field f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LAURENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:ecL` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `laurent_field(f:A ring)`;
                   `ec_laurent(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPEC `f:A ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[POWSER_CONST]);;

let VMC_COEFF_LOW = prove
 (`!f a1 a2 a3 a4 a6:A z n i.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         n <= ec_ford(f,a1,a2,a3,a4,a6) NONE z) /\
        i < n
        ==> laurent_coeff f i (ec_laurent(f,a1,a2,a3,a4,a6) z) = ring_0 f`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[LRF_COEFF_0];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:ecL`] EC_LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_laurent(f:A ring,a1,a2,a3,a4,a6) z`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[INT_LTE_TRANS]);;

let VMC_ORD_FROM_COEFF = prove
 (`!f a1 a2 a3 a4 a6:A z n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!i. i < n
             ==> laurent_coeff f i (ec_laurent(f,a1,a2,a3,a4,a6) z) =
                 ring_0 f)
        ==> z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            n <= ec_ford(f,a1,a2,a3,a4,a6) NONE z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:ecL`] EC_LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_laurent(f:A ring,a1,a2,a3,a4,a6) z`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN ASM_MESON_TAC[]);;

let VMC_COEFF_COMB = prove
 (`!f a1 a2 a3 a4 a6:A z w c i.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f
        ==> laurent_coeff f i
              (ec_laurent(f,a1,a2,a3,a4,a6)
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w))) =
            ring_add f (laurent_coeff f i (ec_laurent(f,a1,a2,a3,a4,a6) z))
              (ring_mul f c
                 (laurent_coeff f i (ec_laurent(f,a1,a2,a3,a4,a6) w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD; VMC_LAURENT_COEFF_CMUL; RING_MUL]);;

let VMC_COEFF_ADD_HIGH = prove
 (`!f a1 a2 a3 a4 a6:A w s m i.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        s IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (s = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) NONE s) /\
        i < m
        ==> laurent_coeff f i
              (ec_laurent(f,a1,a2,a3,a4,a6)
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) w s)) =
            laurent_coeff f i (ec_laurent(f,a1,a2,a3,a4,a6) w)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:ecL`; `m:int`; `i:int`] VMC_COEFF_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_ADD_RZERO THEN MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The leading coefficients of X_G and Y_G, and combinations z + c w.        *)
(* ------------------------------------------------------------------------- *)

let VMC_SUMS_POS = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6)
        ==> (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (FST(ec_coords q))))) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
                (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_ftrans(f,a1,a2,a3,a4,a6) q
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (FST(ec_coords q))))))) /\
            (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
              (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)
                        (poly_const f (SND(ec_coords q))))) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &1 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6)) (g DELETE NONE)
                (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_ftrans(f,a1,a2,a3,a4,a6) q
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (SND(ec_coords q)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CONJ_TAC THEN MATCH_MP_TAC VIN_FORD_SUM_GE THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_DELETE;
              option_DISTINCT; ec_coords] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VIN_TERM_NONE) THEN
  ASM_SIMP_TAC[]);;

let VMC_COEFF_VELU = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> laurent_coeff f (--(&2))
              (ec_laurent(f,a1,a2,a3,a4,a6)
                 (ec_velu_x(f,a1,a2,a3,a4,a6) g)) = ring_1 f /\
            (!i. i < --(&2)
                 ==> laurent_coeff f i
                       (ec_laurent(f,a1,a2,a3,a4,a6)
                          (ec_velu_x(f,a1,a2,a3,a4,a6) g)) = ring_0 f) /\
            laurent_coeff f (--(&3))
              (ec_laurent(f,a1,a2,a3,a4,a6)
                 (ec_velu_y(f,a1,a2,a3,a4,a6) g)) = ring_neg f (ring_1 f) /\
            (!i. i < --(&3)
                 ==> laurent_coeff f i
                       (ec_laurent(f,a1,a2,a3,a4,a6)
                          (ec_velu_y(f,a1,a2,a3,a4,a6) g)) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMC_SUMS_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_velu_x] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `laurent_coeff f (--(&2))
        (ec_laurent(f:A ring,a1,a2,a3,a4,a6)
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VMC_COEFF_ADD_HIGH THEN EXISTS_TAC `&1:int` THEN
      ASM_REWRITE_TAC[RING_SUM] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ec_laurent(f:A ring,a1,a2,a3,a4,a6)
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))`]
        EC_LAURENT_X) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC VMC_COEFF_LOW THEN
    EXISTS_TAC `--(&2):int` THEN ASM_REWRITE_TAC[INT_LE_REFL];
    REWRITE_TAC[ec_velu_y] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `laurent_coeff f (--(&3))
        (ec_laurent(f:A ring,a1,a2,a3,a4,a6)
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VMC_COEFF_ADD_HIGH THEN EXISTS_TAC `&1:int` THEN
      ASM_REWRITE_TAC[RING_SUM] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ec_laurent(f:A ring,a1,a2,a3,a4,a6)
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
        EC_LAURENT_Y) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC VMC_COEFF_LOW THEN
    EXISTS_TAC `--(&3):int` THEN ASM_REWRITE_TAC[INT_LE_REFL]]);;

let VMC_TRANS_COMB = prove
 (`!f a1 a2 a3 a4 a6:A q z w c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f /\
        ec_ftrans(f,a1,a2,a3,a4,a6) q z = z /\
        ec_ftrans(f,a1,a2,a3,a4,a6) q w = w
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w)) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] VIN_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 3 ths]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]));;

let VMC_OB_COMB = prove
 (`!f a1 a2 a3 a4 a6:A p z w c m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        c IN ring_carrier f /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `algebraically_closed_field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f:A ring,a1,a2,a3,a4,a6) p`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:A` o MATCH_MP VEQ_OB_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `&0:int`; `m:int`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `w:ecL`] VEQ_OB_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `m:int`; `&0 + m:int`; `z:ecL`;
                 `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) w`]
    VEQ_OB_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
  INT_ARITH_TAC);;

let VMC_RING_LEMMAS = prove
 (`!(r:B ring) x.
        x IN ring_carrier r
        ==> ring_add r (ring_0 r) (ring_mul r x (ring_0 r)) = ring_0 r /\
            ring_add r x (ring_mul r x (ring_neg r (ring_1 r))) = ring_0 r /\
            ring_add r x (ring_mul r (ring_neg r x) (ring_1 r)) = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VMC_ALG_FINAL = prove
 (`!(r:B ring) (k:C ring) h z y x c d a.
        ring_homomorphism(k,r) h /\
        z IN ring_carrier r /\ y IN ring_carrier r /\ x IN ring_carrier r /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ a IN ring_carrier k /\
        ring_add r (ring_add r z (ring_mul r (h c) y))
                   (ring_mul r (h (ring_neg k d)) x) = h a
        ==> z = ring_add r (h a)
                  (ring_add r (ring_mul r (h d) x)
                              (ring_mul r (h (ring_neg k c)) y))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  SUBGOAL_THEN `(h:C->B) c IN ring_carrier r /\ h d IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The span lemma.                                                           *)
(* ------------------------------------------------------------------------- *)

let VELU_SPAN = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (!p. p IN g ==> --(&3) <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ?al be ga.
              al IN ring_carrier f /\ be IN ring_carrier f /\
              ga IN ring_carrier f /\
              z = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
                         (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                         (ec_velu_y(f,a1,a2,a3,a4,a6) g)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "ge")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMC_COEFF_VELU) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < --(&3)
        ==> laurent_coeff f i (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z) =
            ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC VMC_COEFF_LOW THEN
    EXISTS_TAC `--(&3):int` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    USE_THEN "ge" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = laurent_coeff f (--(&3)) (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z1 = ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
              (ec_velu_y(f,a1,a2,a3,a4,a6) g))` THEN
  SUBGOAL_THEN `z1 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < --(&2)
        ==> laurent_coeff f i (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z1) =
            ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z:ecL`; `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`; `c:A`;
                   `i:int`] VMC_COEFF_COMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC o MATCH_MP
      (INT_ARITH `(i:int) < --(&2) ==> i < --(&3) \/ i = --(&3)`)) THEN
    ASM_SIMP_TAC[VMC_RING_LEMMAS];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = laurent_coeff f (--(&2)) (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z1)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ring_neg f d IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[RING_NEG] THEN
    EXPAND_TAC "d" THEN MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z2 = ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z1
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_neg f d)))
              (ec_velu_x(f,a1,a2,a3,a4,a6) g))` THEN
  SUBGOAL_THEN `z2 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z2" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < --(&1)
        ==> laurent_coeff f i (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z2) =
            ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z1:ecL`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ring_neg f (d:A)`; `i:int`] VMC_COEFF_COMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC o MATCH_MP
      (INT_ARITH `(i:int) < --(&1) ==> i < --(&2) \/ i = --(&2)`)) THEN
    ASM_SIMP_TAC[VMC_RING_LEMMAS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z2:ecL`; `--(&1):int`] VMC_ORD_FROM_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "z2ord") THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q z1 = z1`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VELU_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "z1" THEN MATCH_MP_TAC VMC_TRANS_COMB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q z2 = z2`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VELU_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "z2" THEN MATCH_MP_TAC VMC_TRANS_COMB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al. al IN ring_carrier f /\
         z2 = ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f al)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `z2 = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
     [EXISTS_TAC `ring_0 f:A` THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_FKAPPA_CLAUSES) THEN
      ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    REMOVE_THEN "z2ord" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC VELU_SIMPLE_POLES_CONSTANT THEN
    EXISTS_TAC `g:(A#A)option->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `z1 = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) \/
        &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z1`
      ASSUME_TAC THENL
       [EXPAND_TAC "z1" THEN MATCH_MP_TAC VMC_OB_COMB THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `z2 = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) \/
        &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z2`
      MP_TAC THENL
       [EXPAND_TAC "z2" THEN MATCH_MP_TAC VMC_OB_COMB THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `NONE:(A#A)option`; `p:(A#A)option`; `z2:ecL`]
        EC_FORD_TRANS) THEN
      ASM_SIMP_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `d:A`; `ring_neg f (c:A)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `f:A ring`;
     `\c:A. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
     `z:ecL`; `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`;
     `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`; `c:A`; `d:A`; `al:A`]
    VMC_ALG_FINAL)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Three points on a line, and additivity away from finitely many            *)
(* points.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Three distinct points on a non-vertical line: their x-coordinates are     *)
(* the roots of the cubic, so x1 + x2 + x3 = m^2 + a1 m - a2.                *)
(* ------------------------------------------------------------------------- *)

let VMD_DOMAIN_CANCEL = prove
 (`!r a b c d:A.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\
        ~(a = ring_0 r) /\ ~(b = ring_0 r) /\ ~(c = ring_0 r) /\
        ring_mul r (ring_mul r a (ring_mul r b c)) d = ring_0 r
        ==> d = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul r (ring_mul r a (ring_mul r b c)) d = ring_0 (r:A ring)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL]);;

let VMD_LINE_CUBIC = prove
 (`!f a1 a2 a3 a4 a6 m c x1 x2 x3:A.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        m IN ring_carrier f /\ c IN ring_carrier f /\
        ~(x1 = x2) /\ ~(x1 = x3) /\ ~(x2 = x3) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,ring_add f (ring_mul f m x1) c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,ring_add f (ring_mul f m x2) c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x3,ring_add f (ring_mul f m x3) c))
        ==> x3 = ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
                            (ring_add f a2 (ring_add f x1 x2))`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_sub f x2 (x1:A)`; `ring_sub f x3 (x1:A)`;
    `ring_sub f x3 (x2:A)`;
    `ring_sub f x3
      (ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
                  (ring_add f a2 (ring_add f x1 (x2:A))))`]
   VMD_DOMAIN_CANCEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      RING_TAC];
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC RING_SUB_EQ_0 THEN ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC]);;

let VMD_LINE_SUM_MC = prove
 (`!f a1 a2 a3 a4 a6 m c x1 x2 x3:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        m IN ring_carrier f /\ c IN ring_carrier f /\
        ~(x1 = x2) /\ ~(x1 = x3) /\ ~(x2 = x3) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,ring_add f (ring_mul f m x1) c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,ring_add f (ring_mul f m x2) c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x3,ring_add f (ring_mul f m x3) c))
        ==> ec_add(f,a1,a2,a3,a4,a6)
              (SOME(x1,ring_add f (ring_mul f m x1) c))
              (SOME(x2,ring_add f (ring_mul f m x2) c)) =
            ec_neg(f,a1,a2,a3,a4,a6)
              (SOME(x3,ring_add f (ring_mul f m x3) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier f /\ (x2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:A`; `c:A`; `x1:A`; `x2:A`; `x3:A`] VMD_LINE_CUBIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[ec_add; ec_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div f (ring_sub f (ring_add f (ring_mul f m x2) c)
                           (ring_add f (ring_mul f m x1) c))
               (ring_sub f x2 x1) = (m:A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    REPEAT CONJ_TAC THEN FIRST [RING_CARRIER_TAC; RING_TAC];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN RING_TAC]);;

let EC_LINE_SUM = prove
 (`!f a1 a2 a3 a4 a6:A x1 y1 x2 y2 x3 y3 al be ga.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x3,y3)) /\
        ~(SOME(x1,y1) = SOME(x2,y2)) /\ ~(SOME(x1,y1) = SOME(x3,y3)) /\
        ~(SOME(x2,y2) = SOME(x3,y3)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        ~(ga = ring_0 f) /\
        ring_add f al (ring_add f (ring_mul f be x1) (ring_mul f ga y1)) =
        ring_0 f /\
        ring_add f al (ring_add f (ring_mul f be x2) (ring_mul f ga y2)) =
        ring_0 f /\
        ring_add f al (ring_add f (ring_mul f be x3) (ring_mul f ga y3)) =
        ring_0 f
        ==> ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(x3,y3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f /\
    (x3:A) IN ring_carrier f /\ (y3:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv f (ga:A)` THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier f /\ ring_mul f ga v = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier f /\ y IN ring_carrier f /\
            ring_add f al (ring_add f (ring_mul f be x) (ring_mul f ga y)) =
            ring_0 f
            ==> y = ring_add f (ring_mul f (ring_neg f (ring_mul f be v)) x)
                               (ring_neg f (ring_mul f al v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_mul f ga v = ring_1 (f:A ring)` THEN
    UNDISCH_TAC
     `ring_add f al (ring_add f (ring_mul f be x) (ring_mul f ga y)) =
      ring_0 (f:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y1 = ring_add f (ring_mul f (ring_neg f (ring_mul f be v)) x1)
                    (ring_neg f (ring_mul f al v)) /\
    y2 = ring_add f (ring_mul f (ring_neg f (ring_mul f be v)) x2)
                    (ring_neg f (ring_mul f al v)) /\
    y3 = ring_add f (ring_mul f (ring_neg f (ring_mul f be v)) x3)
                    (ring_neg f (ring_mul f al (v:A)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MATCH_MP_TAC VMD_LINE_SUM_MC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The order of a finite product of nonzero functions is the sum of orders.  *)
(* ------------------------------------------------------------------------- *)

let VMD_FORD_PRODUCT = prove
 (`!f a1 a2 a3 a4 a6:A p (h:K->ecL) s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ FINITE s /\
        (!i. i IN s
             ==> h i IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(h i = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))
        ==> ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) s h IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) s h =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) s h) =
            isum s (\i. ec_ford(f,a1,a2,a3,a4,a6) p (h i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j ==> k <=>
    a /\ b /\ c /\ d /\ e /\ f /\ g /\ h ==> i ==> j ==> k`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; EC_FORD_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
    MP_TAC(MP th (CONJUNCT2 th')) THEN ASSUME_TAC(CONJUNCT1 th'))) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; ISUM_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; EC_FORD_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The chord (or tangent) line through p and r has the divisor               *)
(* (p) + (r) + (-(p + r)) - 3(O): it is the line function of EC_FLINE times  *)
(* the vertical line through p + r.                                          *)
(* ------------------------------------------------------------------------- *)

let VMD_LINE_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A p r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ~(ec_add(f,a1,a2,a3,a4,a6) p r = NONE)
        ==> ?l. l IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                ~(l = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                !q. ec_curve(f,a1,a2,a3,a4,a6) q
                    ==> ec_ford(f,a1,a2,a3,a4,a6) q l =
                        ((if q = p then &1 else &0) +
                         (if q = r then &1 else &0) +
                         (if q = ec_neg(f,a1,a2,a3,a4,a6)
                                   (ec_add(f,a1,a2,a3,a4,a6) p r)
                          then &1 else &0)) -
                        &3 * (if q = NONE then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `?xs ys:A. ec_add(f:A ring,a1,a2,a3,a4,a6) p r = SOME(xs,ys)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ec_add(f:A ring,a1,a2,a3,a4,a6) p r = NONE)` THEN
    SPEC_TAC(`ec_add(f:A ring,a1,a2,a3,a4,a6) p r`,`s:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(xs:A,ys))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[EC_CURVE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xs:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `xs:A`]
    EC_FXMINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `r:(A#A)option`] EC_FLINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fline(f:A ring,a1,a2,a3,a4,a6) p r)
      (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f xs)))` THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EC_FORD_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xs:A`; `ys:A`; `q:(A#A)option`] EC_FORD_VERTICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The product of the translates of l by the points of g: G-invariant, with  *)
(* order at p the sum of the orders of l at p + q.                           *)
(* ------------------------------------------------------------------------- *)

let VMD_ORBIT_PRODUCT = prove
 (`!f a1 a2 a3 a4 a6:A g l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        l IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(l = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
              (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            (!q. q IN g
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
                       (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                          (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l)) =
                     ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                       (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l)) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_ford(f,a1,a2,a3,a4,a6) p
                       (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                          (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l)) =
                     isum g (\q. ec_ford(f,a1,a2,a3,a4,a6)
                                   (ec_add(f,a1,a2,a3,a4,a6) p q) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN g
        ==> ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) q) /\
            ec_ftrans(f,a1,a2,a3,a4,a6) q l IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_ftrans(f,a1,a2,a3,a4,a6) q l =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] VIN_FTRANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q l`;
                   `g:(A#A)option->bool`] VMD_FORD_PRODUCT) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q l`; `g:(A#A)option->bool`] o
     MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\r. ec_add(f:A ring,a1,a2,a3,a4,a6) q r`;
      `\r. ec_add(f:A ring,a1,a2,a3,a4,a6)
             (ec_neg(f,a1,a2,a3,a4,a6) q) r`] THEN
    ASM_SIMP_TAC[EC_FTRANS_ADD];
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`;
                   `\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q l`;
                   `g:(A#A)option->bool`] VMD_FORD_PRODUCT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[EC_FORD_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* Small facts: p + q = O iff q = -p; a sum of nonnegative terms with one    *)
(* positive term is positive.                                                *)
(* ------------------------------------------------------------------------- *)

let VMD_ADD_EQ_NONE = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> (ec_add(f,a1,a2,a3,a4,a6) p q = NONE <=>
             q = ec_neg(f,a1,a2,a3,a4,a6) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) q`]
    EC_ADD_NEG_EQ_NONE) THEN
  ASM_SIMP_TAC[EC_NEG_NEG; EC_CURVE_NEG] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[EC_NEG_NEG]);;

let VMD_ISUM_POS_LT = prove
 (`!(f:K->int) s a.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) /\ &0 < f a
        ==> &0 < isum s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->int`; `s:K->bool`; `a:K`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= isum (s DELETE (a:K)) (f:K->int)` MP_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < (f:K->int) a` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A combination al + be X_G + ga Y_G with a pole of order 3 at O has        *)
(* ga <> 0; its value at an affine point outside G.                          *)
(* ------------------------------------------------------------------------- *)

let VMD_SPAN_GA = prove
 (`!f a1 a2 a3 a4 a6:A g z al be ga.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE z = --(&3) /\
        z = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
                   (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                   (ec_velu_y(f,a1,a2,a3,a4,a6) g)))
        ==> ~(ga = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `z:ecL`)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `ga:A`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f al))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
             (ec_velu_x(f,a1,a2,a3,a4,a6) g))` THEN
  SUBGOAL_THEN
   `ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f al))
      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
           (ec_velu_x(f,a1,a2,a3,a4,a6) g))
        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)))
           (ec_velu_y(f,a1,a2,a3,a4,a6) g))) = w`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    (ec_velu_x(f,a1,a2,a3,a4,a6) g = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     --(&2) <= ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_velu_x(f,a1,a2,a3,a4,a6) g))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
     --(&2) <= ec_ford(f,a1,a2,a3,a4,a6) NONE w)`
  MP_TAC THENL [EXPAND_TAC "w" THEN VEQ_OB_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let VMD_SPAN_VALUE = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0 al be ga.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
                     (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                     (ec_velu_y(f,a1,a2,a3,a4,a6) g))))
              (ring_add f al
                (ring_add f
                  (ring_mul f be
                     (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
                  (ring_mul f ga
                     (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) (c:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`;
                   `poly_const (f:A ring) (c:A):(1->num)->A`]
      EC_FAT_FPOLY) THEN
    ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_FAT_ADD THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_FAT_MUL THEN ASM_SIMP_TAC[]);;

let VMD_SPAN_ZERO = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0 al be ga.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
                 (ec_velu_x(f,a1,a2,a3,a4,a6) g))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                 (ec_velu_y(f,a1,a2,a3,a4,a6) g))) =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
                     (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                     (ec_velu_y(f,a1,a2,a3,a4,a6) g))))
        ==> ring_add f al
              (ring_add f
                (ring_mul f be (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
                (ring_mul f ga
                   (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`; `al:A`; `be:A`;
                 `ga:A`] VMD_SPAN_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`; `y0:A`;
    `ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f al))
       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be))
            (ec_velu_x(f,a1,a2,a3,a4,a6) g))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
            (ec_velu_y(f,a1,a2,a3,a4,a6) g)))`;
    `ring_add f al
       (ring_add f
         (ring_mul f be (ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
         (ring_mul f ga (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)))))`]
   EC_FAT_FORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[EC_FAT_IN_CARRIER; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For p, r and -(p + r) outside G, the points phi(p), phi(r), phi(-(p + r)) *)
(* of E/G lie on a non-vertical line al + be X + ga Y = 0: the product H of  *)
(* the translates of the chord through p and r by G has poles of order 3     *)
(* exactly at the points of G, so H = al + be X_G + ga Y_G with ga <> 0      *)
(* (VELU_SPAN), and H vanishes at p, r and -(p + r).                         *)
(* ------------------------------------------------------------------------- *)

let VMD_LINE_SPAN = prove
 (`!f a1 a2 a3 a4 a6:A g p r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ~(p IN g) /\ ~(r IN g) /\ ~(ec_add(f,a1,a2,a3,a4,a6) p r IN g)
        ==> ?al be ga.
              al IN ring_carrier f /\ be IN ring_carrier f /\
              ga IN ring_carrier f /\ ~(ga = ring_0 f) /\
              !s. s = p \/ s = r \/
                  s = ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)
                  ==> ring_add f al
                        (ring_add f
                          (ring_mul f be (ec_velu_px(f,a1,a2,a3,a4,a6) g s))
                          (ring_mul f ga (ec_velu_py(f,a1,a2,a3,a4,a6) g s))) =
                      ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P q. ec_curve(f:A ring,a1,a2,a3,a4,a6) P /\ ~(P IN g) /\ q IN g
          ==> ~(ec_add(f,a1,a2,a3,a4,a6) P q IN g)`
  (LABEL_TAC "coset") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r) /\
    ~(ec_add(f:A ring,a1,a2,a3,a4,a6) p r = NONE) /\
    ec_curve(f,a1,a2,a3,a4,a6)
      (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)) /\
    ~(ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r) IN g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ec_add(f:A ring,a1,a2,a3,a4,a6) p r IN g)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_add(f:A ring,a1,a2,a3,a4,a6) p r =
      ec_neg(f,a1,a2,a3,a4,a6)
        (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[EC_NEG_NEG; EC_CURVE_ADD]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `r:(A#A)option`] VMD_LINE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p3 = ec_neg(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)` THEN
  DISCH_THEN(X_CHOOSE_THEN `l:ecL` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = NONE:(A#A)option) /\ ~(r = NONE:(A#A)option) /\
                ~(p3 = NONE:(A#A)option)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `l:ecL`] VMD_ORBIT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H = ring_product (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) g
          (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q l)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordl")))) THEN
  SUBGOAL_THEN
   `!P. ec_curve(f:A ring,a1,a2,a3,a4,a6) P
        ==> ec_ford(f,a1,a2,a3,a4,a6) P H =
            isum g
             (\q. ((if ec_add(f,a1,a2,a3,a4,a6) P q = p then &1 else &0) +
                   (if ec_add(f,a1,a2,a3,a4,a6) P q = r then &1 else &0) +
                   (if ec_add(f,a1,a2,a3,a4,a6) P q = p3 then &1 else &0)) -
                  &3 * (if ec_add(f,a1,a2,a3,a4,a6) P q = NONE
                        then &1 else &0))`
  (LABEL_TAC "ord") THENL
   [X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "ordl" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[EC_CURVE_ADD];
    REMOVE_THEN "ordl" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!P q. ec_curve(f:A ring,a1,a2,a3,a4,a6) P /\ ~(P IN g) /\ q IN g
          ==> &0:int <=
              ((if ec_add(f,a1,a2,a3,a4,a6) P q = p then &1 else &0) +
               (if ec_add(f,a1,a2,a3,a4,a6) P q = r then &1 else &0) +
               (if ec_add(f,a1,a2,a3,a4,a6) P q = p3 then &1 else &0)) -
              &3 * (if ec_add(f,a1,a2,a3,a4,a6) P q = NONE then &1 else &0)`
  (LABEL_TAC "nn") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(ec_add(f:A ring,a1,a2,a3,a4,a6) P q = NONE)`
     (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN
      REMOVE_THEN "coset"
       (MP_TAC o SPECL [`P:(A#A)option`; `q:(A#A)option`]) THEN
      ASM_REWRITE_TAC[];
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. ec_curve(f:A ring,a1,a2,a3,a4,a6) P /\ ~(P IN g)
        ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) P H`
  (LABEL_TAC "o1") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC ISUM_POS_LE THEN
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN g ==> ec_ford(f:A ring,a1,a2,a3,a4,a6) P H = --(&3)`
  (LABEL_TAC "o2") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `isum g (\q. if q = ec_neg(f:A ring,a1,a2,a3,a4,a6) P then --(&3)
                  else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `ec_add(f:A ring,a1,a2,a3,a4,a6) P q IN g` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ec_add(f:A ring,a1,a2,a3,a4,a6) P q = p) /\
        ~(ec_add(f,a1,a2,a3,a4,a6) P q = r) /\
        ~(ec_add(f,a1,a2,a3,a4,a6) P q = p3)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN DISCH_TAC THEN
        UNDISCH_TAC `ec_add(f:A ring,a1,a2,a3,a4,a6) P q IN g` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `P:(A#A)option`; `q:(A#A)option`] VMD_ADD_EQ_NONE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[ISUM_DELTA] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s = p \/ s = r \/ s = p3
        ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) s /\ ~(s IN g) /\
            ~(s = NONE) /\ &0 < ec_ford(f,a1,a2,a3,a4,a6) s H`
  (LABEL_TAC "o3") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_curve(f:A ring,a1,a2,a3,a4,a6) s /\ ~(s IN g) /\ ~(s = NONE) /\
      &0:int < ((if s = p then &1 else &0) + (if s = r then &1 else &0) +
                (if s = p3 then &1 else &0)) -
               &3 * (if s = NONE then &1 else &0)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VMD_ISUM_POS_LT THEN
    EXISTS_TAC `NONE:(A#A)option` THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 ec_add)] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check
        (can (term_match [] `&0:int < x`) o concl)) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `H:ecL`] VELU_SPAN) THEN
  REMOVE_THEN "ord" (K ALL_TAC) THEN REMOVE_THEN "nn" (K ALL_TAC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INT_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`al:A`; `be:A`; `ga:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `be:A`; `ga:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `H:ecL`; `al:A`; `be:A`; `ga:A`]
      VMD_SPAN_GA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:(A#A)option` THEN
  USE_THEN "o3" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN `?x0 y0:A. (s:(A#A)option) = SOME(x0,y0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(s = NONE:(A#A)option)` THEN
    SPEC_TAC(`s:(A#A)option`,`s:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`; `al:A`; `be:A`;
                 `ga:A`] VMD_SPAN_ZERO) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Additivity at a good pair: phi(p + r) = phi(p) + phi(r) on E/G when       *)
(* phi(p), phi(r) and phi(-(p + r)) are affine and pairwise distinct.        *)
(* ------------------------------------------------------------------------- *)

let VMD_VELU_COEFFS = prove
 (`!f a1 a2 a3 a4 a6:A g.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_velu_a4(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
            ec_velu_a6(f,a1,a2,a3,a4,a6) g IN ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN RING_CARRIER_TAC);;

let VMD_CORE = prove
 (`!f a1 a2 a3 a4 a6:A g p r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ~(p IN g) /\ ~(r IN g) /\ ~(ec_add(f,a1,a2,a3,a4,a6) p r IN g) /\
        ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 IN g) /\
        ~(ring_add f
              (ring_mul f (ring_of_num f 2)
                          (ec_velu_py(f,a1,a2,a3,a4,a6) g p))
              (ring_add f (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g p))
                          a3) = ring_0 f) /\
        ~(ec_velu_map(f,a1,a2,a3,a4,a6) g p =
          ec_velu_map(f,a1,a2,a3,a4,a6) g r) /\
        ~(ec_velu_map(f,a1,a2,a3,a4,a6) g
            (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)) =
          ec_velu_map(f,a1,a2,a3,a4,a6) g r) /\
        ~(?q. q IN g /\
              ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r) =
              ec_add(f,a1,a2,a3,a4,a6) p q)
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p r) =
            ec_add(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r) /\
    ec_curve(f,a1,a2,a3,a4,a6)
      (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)) /\
    ~(ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r) IN g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ec_add(f:A ring,a1,a2,a3,a4,a6) p r IN g)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_add(f:A ring,a1,a2,a3,a4,a6) p r =
      ec_neg(f,a1,a2,a3,a4,a6)
        (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[EC_NEG_NEG; EC_CURVE_ADD]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g
        (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)) =
      ec_velu_map(f,a1,a2,a3,a4,a6) g p)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ec_neg(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `r:(A#A)option`]
    VMD_LINE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`al:A`; `be:A`; `ga:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "line"))))) THEN
  SUBGOAL_THEN
   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p r) =
    ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
      (ec_velu_map(f,a1,a2,a3,a4,a6) g
        (ec_neg(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `ec_neg(f:A ring,a1,a2,a3,a4,a6)
                      (ec_add(f,a1,a2,a3,a4,a6) p r)`] VELU_MAP_NEG) THEN
    ASM_SIMP_TAC[EC_NEG_NEG];
    ALL_TAC] THEN
  ABBREV_TAC
   `p3 = ec_neg(f:A ring,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p r)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. ec_curve(f:A ring,a1,a2,a3,a4,a6) x /\ ~(x IN g)
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g x =
            SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g x,
                 ec_velu_py(f,a1,a2,a3,a4,a6) g x) /\
            ec_curve(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                     ec_velu_a6(f,a1,a2,a3,a4,a6) g)
              (SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g x,
                    ec_velu_py(f,a1,a2,a3,a4,a6) g x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(A#A)option` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ec_velu_map]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x:(A#A)option`] VELU_MAP_CURVE) THEN
    ASM_REWRITE_TAC[ec_velu];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) &&
    can (term_match [] `ec_velu_map E (g:(A#A)option->bool) x = y`)
        (rand(concl th))))) THEN
  ASM_SIMP_TAC[ec_velu] THEN REPEAT DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_LINE_SUM THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `be:A`; `ga:A`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
  REMOVE_THEN "line" MATCH_MP_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness in groups: translates and inverted translates of a finite set, *)
(* preimages under a homomorphism with finite kernel, and the points p with  *)
(* -(p + r) in p + G (that is, 2p + r in G) in an abelian group.             *)
(* ------------------------------------------------------------------------- *)

let VMD_GROUP_SETS = prove
 (`!G (r:A) s.
        r IN group_carrier G /\ FINITE s
        ==> FINITE {p | p IN group_carrier G /\ group_mul G p r IN s} /\
            FINITE {p | p IN group_carrier G /\
                        group_inv G (group_mul G p r) IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
   [EXISTS_TAC `IMAGE (\u. group_mul G u (group_inv G r)) (s:A->bool)`;
    EXISTS_TAC
     `IMAGE (\u. group_mul G (group_inv G u) (group_inv G r)) (s:A->bool)`]
  THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `p:A` THEN STRIP_TAC THENL
   [EXISTS_TAC `group_mul G p r:A`;
    EXISTS_TAC `group_inv G (group_mul G p r):A`] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV;
               GROUP_MUL_RINV; GROUP_MUL_RID]);;

let VMD_HOM_PREIMAGE = prove
 (`!G H (h:A->B) w.
        group_homomorphism(G,H) h /\ FINITE w /\
        FINITE {x | x IN group_carrier G /\ h x = group_id H}
        ==> FINITE {x | x IN group_carrier G /\ h x IN w}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ (h:A->B) x IN w} =
    UNIONS (IMAGE (\y. {x | x IN group_carrier G /\ h x = y}) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_UNIONS] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `{x | x IN group_carrier G /\ (h:A->B) x = y} = {}` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (group_mul G (x0:A))
          {x | x IN group_carrier G /\ (h:A->B) x = group_id H}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A->B) x0 = y` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `group_mul G (group_inv G x0) (x:A)` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
               GROUP_MUL_LID] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV;
                 GROUP_MUL_LINV]));;

let VMD_HALF_FINITE = prove
 (`!G g (r:A).
        abelian_group G /\ g subgroup_of G /\ FINITE g /\
        r IN group_carrier G /\
        FINITE {u | u IN group_carrier G /\ group_pow G u 2 IN g}
        ==> FINITE {p | p IN group_carrier G /\
                        ?q. q IN g /\
                            group_inv G (group_mul G p r) = group_mul G p q}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x | x IN group_carrier G /\
         group_pow G x 2 IN
         IMAGE (\q. group_inv G (group_mul G r q)) (g:A->bool)}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x 2`;
                   `IMAGE (\q. group_inv G (group_mul G r q)) (g:A->bool)`]
      VMD_HOM_PREIMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; FINITE_IMAGE] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `p:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:A`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G p r) (group_mul G p (q:A))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC])
    THEN ASM_SIMP_TAC[GROUP_MUL];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* phi_G is additive away from finitely many points.                         *)
(* ------------------------------------------------------------------------- *)

let VMD_FINITE_COVER = prove
 (`!P (s1:A->bool) s2 s3 s4 s5 s6 s7.
        (!x. P x
             ==> x IN s1 \/ x IN s2 \/ x IN s3 \/ x IN s4 \/ x IN s5 \/
                 x IN s6 \/ x IN s7)
        ==> FINITE s1 ==> FINITE s2 ==> FINITE s3 ==> FINITE s4 ==>
            FINITE s5 ==> FINITE s6 ==> FINITE s7
        ==> FINITE {x | P x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `s1 UNION s2 UNION s3 UNION s4 UNION s5 UNION s6 UNION
              (s7:A->bool)` THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET; IN_UNION; IN_ELIM_THM]);;

let VELU_MAP_ADD_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A g r.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) r
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ~(ec_velu_map(f,a1,a2,a3,a4,a6) g
                            (ec_add(f,a1,a2,a3,a4,a6) p r) =
                          ec_add(ec_velu(f,a1,a2,a3,a4,a6) g)
                            (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                            (ec_velu_map(f,a1,a2,a3,a4,a6) g r))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `(r:(A#A)option) IN g` THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY]
      `s = {} ==> FINITE(s:(A#A)option->bool)`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `p:(A#A)option` THEN
    ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g r = NONE`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[ec_velu_map]; ALL_TAC] THEN
    REWRITE_TAC[ec_velu; CONJUNCT1(CONJUNCT2 ec_add)] THEN
    ASM_SIMP_TAC[VELU_MAP_INVARIANT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(f,a1,a2,a3,a4,a6) /\
    group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_neg(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
    ec_add(f,a1,a2,a3,a4,a6) /\
    abelian_group(ec_group(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular;
                 ABELIAN_EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ec_curve(f:A ring,a1,a2,a3,a4,a6) <=>
        ec_curve(f,a1,a2,a3,a4,a6) x`
  ASSUME_TAC THENL [REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s1") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g r`]
    VELU_MAP_FIBRE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fib") THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `g:(A#A)option->bool`; `r:(A#A)option`] VMD_HALF_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "s1" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `r:(A#A)option`;
                 `g:(A#A)option->bool`] VMD_GROUP_SETS) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `r:(A#A)option`;
                 `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                       ec_velu_map(f,a1,a2,a3,a4,a6) g p =
                       ec_velu_map(f,a1,a2,a3,a4,a6) g r}`]
    VMD_GROUP_SETS) THEN
  REMOVE_THEN "fib" (fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  REMOVE_THEN "s1" MP_TAC THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC VMD_FINITE_COVER THEN
  X_GEN_TAC `p:(A#A)option` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_CURVE_NEG; EC_CURVE_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `(~b ==> a) ==> ~a ==> b`) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC VMD_CORE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism, surjectivity, fibres and the quotient.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A map between abelian groups, with G infinite, that is additive in its    *)
(* first argument away from a finite set for each fixed second argument, is  *)
(* additive: compare both sides after adding a well-chosen s.                *)
(* ------------------------------------------------------------------------- *)

let VME_HOM_COFINITE = prove
 (`!G H (f:A->B).
        abelian_group G /\ abelian_group H /\ INFINITE(group_carrier G) /\
        (!x. x IN group_carrier G ==> f x IN group_carrier H) /\
        (!r. r IN group_carrier G
             ==> FINITE {p | p IN group_carrier G /\
                             ~(f(group_mul G p r) = group_mul H (f p) (f r))})
        ==> !p r. p IN group_carrier G /\ r IN group_carrier G
                  ==> f(group_mul G p r) = group_mul H (f p) (f r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2
   (LABEL_TAC "abh") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "fc") (LABEL_TAC "fin"))))) THEN
  MAP_EVERY X_GEN_TAC [`p:A`; `r:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_carrier G:A->bool`;
    `{x | x IN group_carrier G /\
          ~((f:A->B)(group_mul G x r) = group_mul H (f x) (f r))} UNION
     {x | x IN group_carrier G /\
          ~((f:A->B)(group_mul G x (group_mul G p r)) =
            group_mul H (f x) (f(group_mul G p r)))} UNION
     IMAGE (\t. group_mul G t (group_inv G r))
       {x | x IN group_carrier G /\
            ~((f:A->B)(group_mul G x p) = group_mul H (f x) (f p))}`]
   INFINITE_AVOID_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC FINITE_IMAGE) THEN
    REMOVE_THEN "fin" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` MP_TAC) THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; DE_MORGAN_THM] THEN
  ASM_CASES_TAC `(s:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2
   (LABEL_TAC "e2")
   (MP_TAC o SPEC `group_mul G s r:A` o REWRITE_RULE[NOT_EXISTS_THM]))) THEN
  SUBGOAL_THEN `group_mul G (group_mul G s r) (group_inv G r):A = s`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_TAC] THEN
  MATCH_MP_TAC(ISPEC `H:B group` GROUP_MUL_LCANCEL_IMP) THEN
  EXISTS_TAC `(f:A->B) s` THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  REMOVE_THEN "e2" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_mul G s (group_mul G p r):A = group_mul G (group_mul G s r) p`
  SUBST1_TAC THENL
   [USE_THEN "ab" (MP_TAC o SPECL [`p:A`; `r:A`] o
      REWRITE_RULE[abelian_group]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "abh" (MP_TAC o SPECL [`(f:A->B) p`; `(f:A->B) r`] o
      REWRITE_RULE[abelian_group]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The groups E and E/G, and E(k) infinite.                                  *)
(* ------------------------------------------------------------------------- *)

let VME_EC_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6) /\
            group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) = ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6) /\
            abelian_group(ec_group(f,a1,a2,a3,a4,a6))`,
  SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular;
           ABELIAN_EC_GROUP]);;

let VME_VELU_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            group_id(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) = NONE /\
            group_inv(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            group_mul(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_add(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            abelian_group(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_velu] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  MATCH_MP_TAC VME_EC_GROUP THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

let VME_CURVE_INFINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> INFINITE(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE) THEN
  REWRITE_TAC[INFINITE; CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\p:(A#A)option. FST(ec_coords p))
                    (ec_curve(f,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    EC_CURVE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
  EXISTS_TAC `SOME(x:A,y:A)` THEN ASM_REWRITE_TAC[ec_coords; IN]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero function with a pole has a zero (its orders add up to 0), and   *)
(* the orders of X_G - c: poles of order 2 on G, regular elsewhere.          *)
(* ------------------------------------------------------------------------- *)

let VME_FORD_ZERO_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A z p0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_curve(f,a1,a2,a3,a4,a6) p0 /\
        ec_ford(f,a1,a2,a3,a4,a6) p0 z < &0
        ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                &0 < ec_ford(f,a1,a2,a3,a4,a6) p z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`]
    EC_FORD_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `z:ecL`;
    `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
          ~(ec_ford(f,a1,a2,a3,a4,a6) p (z:ecL) = &0)}`] EC_FORD_SUM) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN
  REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM; INT_NOT_LT] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INT_ARITH `!x:int. x < &0 ==> ~(x = &0)`) THEN
  MP_TAC(ISPECL [`\p. ec_ford(f:A ring,a1,a2,a3,a4,a6) p (z:ecL)`;
                 `\p:(A#A)option. &0:int`;
                 `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                       ~(ec_ford(f,a1,a2,a3,a4,a6) p (z:ecL) = &0)}`]
    ISUM_LT) THEN
  ASM_REWRITE_TAC[ISUM_0; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    EXISTS_TAC `p0:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_ford(f:A ring,a1,a2,a3,a4,a6) p0 (z:ecL) < &0` THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* phi_G is a homomorphism (additive away from finitely many points, and     *)
(* E(k) is infinite), it is surjective (X_G - x' has a zero), its fibres     *)
(* are the cosets of G, and E/G is the quotient group E/G.                   *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_HOM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_homomorphism
              (ec_group(f,a1,a2,a3,a4,a6),
               ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ec_curve(f,a1,a2,a3,a4,a6)
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g x IN
            ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
    VME_HOM_COFINITE) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VME_CURVE_INFINITE] THEN REWRITE_TAC[IN] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_MAP_ADD_COFINITE THEN
    ASM_REWRITE_TAC[];
    MESON_TAC[]]);;

let VELU_MAP_SURJECTIVE = prove
 (`!f a1 a2 a3 a4 a6:A g p'.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) p'
        ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                ec_velu_map(f,a1,a2,a3,a4,a6) g p = p'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) p'` THEN
  SPEC_TAC(`p':(A#A)option`,`p':(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    ASM_REWRITE_TAC[ec_curve; ec_velu_map];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x':A`; `y':A`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[ec_velu; ec_curve] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x':A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Z = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_velu_x(f,a1,a2,a3,a4,a6) g)
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x'))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pole") (LABEL_TAC "reg")))) THEN
  SUBGOAL_THEN
   `?x0 y0:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
              ~(SOME(x0,y0) IN g) /\
              &0 < ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (Z:ecL)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Z:ecL`; `NONE:(A#A)option`] VME_FORD_ZERO_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ec_curve] THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM] THEN
    ASM_SIMP_TAC[INT_ARITH `~(&0:int < --(&2))`] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x0:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y0:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pole" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
    POP_ASSUM MP_TAC THEN
    MATCH_MP_TAC(TAUT `(c ==> ~b) ==> c ==> (a ==> b) ==> ~a`) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `(poly_const (f:A ring) x':(1->num)->A)`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x')`;
                 `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))`;
                 `x':A`] EC_FAT_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `Z:ecL`;
                 `ring_sub f (ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g
                                (SOME(x0,y0))) x'`] EC_FAT_FORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))`]
    EC_FAT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))`]
    EC_FAT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))`;
                 `x':A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`] VELU_MAP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ec_velu_map]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `x':A`; `y':A`;
                 `ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))`]
    EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[GSYM ec_velu; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [EXISTS_TAC `SOME(x0:A,y0:A)` THEN ASM_REWRITE_TAC[ec_velu_map];
    EXISTS_TAC `ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))` THEN
    ASM_SIMP_TAC[EC_CURVE_NEG] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`] VELU_MAP_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ec_velu_map; ec_velu; ec_neg; option_INJ; PAIR_EQ] THEN
    MATCH_MP_TAC RING_RNEG_UNIQUE THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]]);;

let VELU_MAP_FIBRES = prove
 (`!f a1 a2 a3 a4 a6:A g p p'.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) p'
        ==> (ec_velu_map(f,a1,a2,a3,a4,a6) g p' =
             ec_velu_map(f,a1,a2,a3,a4,a6) g p <=>
             ec_add(f,a1,a2,a3,a4,a6) p' (ec_neg(f,a1,a2,a3,a4,a6) p) IN g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
    GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p':(A#A)option`; `p:(A#A)option`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[group_div] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p'
                    (ec_neg(f,a1,a2,a3,a4,a6) p)`]
    VELU_MAP_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p'`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`]
    GROUP_DIV_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN] THEN CONJ_TAC THEN
    MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[group_div] THEN MESON_TAC[]]);;

let VELU_QUOTIENT = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> quotient_group (ec_group(f,a1,a2,a3,a4,a6)) g isomorphic_group
            ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_kernel (ec_group(f,a1,a2,a3,a4,a6),
                  ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                 (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g) = g`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:(A#A)option` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
    ASM_SIMP_TAC[VELU_MAP_KERNEL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
    FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:(A#A)option` THEN
  REWRITE_TAC[IN_IMAGE] THEN REWRITE_TAC[IN] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VELU_MAP_CURVE THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VELU_MAP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_veluiso_iface;;
type_invention_error := ellport_veluiso_tie;;
