(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two reductions of  *)
(* a place, and the second divisor law of a model for one function by        *)
(* compensation with a unit of the second ring.                              *)
(*                                                                           *)
(* Setting: k0 an algebraically closed field algebraic over the rationals,   *)
(* v a valuation ring of k0 over q with a homomorphism red into a field k of *)
(* characteristic q, sp the place map of a place specialization, F the       *)
(* function field of level N q over k0, with the functions j and j(q^q). A   *)
(* place W of F has two reductions R1 W and R2 W: sp of its restrictions     *)
(* along the two maps of the level N. A prolongation tuple (w1,r1), (w2,r2)  *)
(* is a pair of regular prolongations of v to F whose residue maps go to the *)
(* function field of level N over the residue field of v; iota maps that     *)
(* field to the function field of X_0(N) over k.                             *)
(*                                                                           *)
(* Places.                                                                   *)
(*  - X0N_SP_AFFINE_IFF: the reduction sp w of a place w of the level N is   *)
(*    affine iff j - a has positive order at w for some a in v (the laws of  *)
(*    sp on j and on the poles of j);                                        *)
(*  - X0NQ_J_MEM_IFF_JQ_MEM: j is regular at W iff j(q^q) is;                *)
(*  - X0NQ_REDUCE_AFFINE_IFF: R1 W is affine iff R2 W is, iff j has a value  *)
(*    in v at W, iff j(q^q) has one (the theorem on the poles of the centres *)
(*    of W along the two maps, X0NQ_KRONECKER_POLES);                        *)
(*  - X0NQ_PLACE_DICHOTOMY: if R1 W is affine then j is regular at W; if     *)
(*    not, j has a pole at W or j and j(q^q) both have order 0 at W; a       *)
(*    cuspidal place has a first reduction that is not affine.               *)
(*                                                                           *)
(* Compensation.                                                             *)
(*  - X0NQ_DIVISOR_LAW_SND_OF_COMPENSATOR: let the tuple satisfy the second  *)
(*    divisor law (a law on the functions that are units of both rings).     *)
(*    Let f be a unit of w2, y a place of X_0(N) over k that the square of   *)
(*    Frobenius moves, and t a unit of w2 that is not a unit of w1, has      *)
(*    order 0 at the places of strict second kind over y, and whose second   *)
(*    residue has order 0 at y. Then the divisor of f, filtered to the       *)
(*    places of strict second kind and pushed forward by R2, has at y the    *)
(*    order of the second residue of f. Proof: some g = f^n t^i with n > 0   *)
(*    is a unit of w1 (X0NQ_POWER_TIMES_UNIT_POWER_FST_INTEGER), hence of    *)
(*    both rings; the law at g, the additivity of the filtered image and of  *)
(*    the order of the residue, and the two conditions on t give n times     *)
(*    the claim.                                                             *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - CURVE_ORD_POW_MUL_ZPOW, CURVE_ORD_EQ_0_OF_VALUE_ONE,                   *)
(*    CURVE_ORD_POS_PREIMAGE_IFF, CURVE_ORD_HOMOMORPHISM_MUL,                *)
(*    CURVE_ORD_HOMOMORPHISM_POW_MUL_ZPOW;                                   *)
(*  - RING_POW_1_MUL_ZPOW_NEG1, FIELD_DIV_MUL_DIV_CANCEL;                    *)
(*  - REGULAR_PROLONGATION_POW_MUL_ZPOW;                                     *)
(*  - FRAG_FILTER_IMAGE_COMBINE, FRAG_FILTER_IMAGE_EQ_0,                     *)
(*    CURVE_FILTER_IMAGE_POW_MUL_ZPOW.                                       *)
(*                                                                           *)
(* The needs lines stand in the order of a fresh load. The file pins the     *)
(* numeral priorities after its needs lines and restores the interface and   *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_x0model_compensate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/curvedivisorfilter.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
(* Priorities and flag as mg_x0model_kronecker.ml set them at this place. *)
type_invention_error := true;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := true;;

let mg_x0model_compensate_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Orders, powers, filtered images of divisors                               *)
(* ------------------------------------------------------------------------- *)

(* The order of a power times an integer power.                              *)
let CURVE_ORD_POW_MUL_ZPOW = prove
 (`!k l (h:A->B) w x y n j.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> curve_ord l w
              (ring_mul l (ring_pow l x n) (group_zpow (unit_group l) y j)) =
            &n * curve_ord l w x + j * curve_ord l w y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (x:B) n`; `group_zpow (unit_group l) (y:B) j`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; UNIT_GROUP_ZPOW_IN_CARRIER;
               UNIT_GROUP_ZPOW_NONZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `n:num`] CURVE_ORD_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                 `j:int`] CURVE_ORD_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* A function with the value 1 at a place has order zero there.              *)
let CURVE_ORD_EQ_0_OF_VALUE_ONE = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\
        (x = h(ring_1 k) \/
         &0 < curve_ord l w (ring_sub l x (h(ring_1 k))))
        ==> curve_ord l w x = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_1 k:A`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B)(ring_1 k) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_1]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l (x:B) ((h:A->B)(ring_1 k)) = ring_0 l` THENL
   [UNDISCH_TAC
     `&0 < curve_ord l w (ring_sub l (x:B) ((h:A->B)(ring_1 k)))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B)(ring_1 k) = ring_0 l)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(h:A->B)(ring_1 k)`;
                 `ring_sub l (x:B) ((h:A->B)(ring_1 k))`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `ring_add l ((h:A->B)(ring_1 k)) (ring_sub l x (h(ring_1 k))) = x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `ring_add r c (ring_sub r (x:A) c) = x`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* Positive order at the preimage of a place under a homomorphism of fields. *)
let CURVE_ORD_POS_PREIMAGE_IFF = prove
 (`!k l l' (h:A->B) (h':A->C) (g:B->C) w x.
        field l /\ curve_place (k,l') h' w /\ ring_homomorphism (l,l') g /\
        curve_place (k,l) h {y | y IN ring_carrier l /\ g y IN w} /\
        x IN ring_carrier l
        ==> (&0 < curve_ord l {y | y IN ring_carrier l /\ g y IN w} x <=>
             &0 < curve_ord l' w (g x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w0 = {y:B | y IN ring_carrier l /\ (g:B->C) y IN w}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`;
                 `ring_inv l (x:B)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h':A->C`; `g:B->C`;
                 `w:C->bool`; `ring_inv l (x:B)`]
    CURVE_PLACE_PREIMAGE_IN_IFF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `w:C->bool`;
                 `(g:B->C) x`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* The order of the image of a product under a homomorphism of fields.       *)
let CURVE_ORD_HOMOMORPHISM_MUL = prove
 (`!(fb:C ring) k l (h:A->B) (iota:C->B) y a b.
        field fb /\ ring_homomorphism (fb,l) iota /\ curve_place (k,l) h y /\
        a IN ring_carrier fb /\ ~(a = ring_0 fb) /\
        b IN ring_carrier fb /\ ~(b = ring_0 fb)
        ==> curve_ord l y (iota (ring_mul fb a b)) =
            curve_ord l y (iota a) + curve_ord l y (iota b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_monomorphism (fb:C ring,l:B ring) iota` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fb:C ring`; `l:B ring`; `iota:C->B`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`;
                 `(iota:C->B) a`; `(iota:C->B) b`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER]);;

(* The order of the image of a power times an integer power under a          *)
(* homomorphism of fields.                                                   *)
let CURVE_ORD_HOMOMORPHISM_POW_MUL_ZPOW = prove
 (`!(fb:C ring) k l (h:A->B) (iota:C->B) y a b n j.
        field fb /\ ring_homomorphism (fb,l) iota /\ curve_place (k,l) h y /\
        a IN ring_carrier fb /\ ~(a = ring_0 fb) /\
        b IN ring_carrier fb /\ ~(b = ring_0 fb)
        ==> curve_ord l y
              (iota (ring_mul fb (ring_pow fb a n)
                       (group_zpow (unit_group fb) b j))) =
            &n * curve_ord l y (iota a) + j * curve_ord l y (iota b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_monomorphism (fb:C ring,l:B ring) iota` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (fb:C ring,l:B ring) iota` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:C->B) (ring_mul fb (ring_pow fb a n)
                    (group_zpow (unit_group fb) b j)) =
    ring_mul l (ring_pow l (iota a) n)
               (group_zpow (unit_group l) (iota b) j)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`fb:C ring`; `l:B ring`; `iota:C->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`fb:C ring`; `l:B ring`; `iota:C->B`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`fb:C ring`; `l:B ring`; `iota:C->B`; `b:C`; `j:int`]
      FIELD_EXTENSION_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; UNIT_GROUP_ZPOW_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`;
                 `(iota:C->B) a`; `(iota:C->B) b`; `n:num`; `j:int`]
    CURVE_ORD_POW_MUL_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER]);;

(* A quotient as a first power times the inverse power.                      *)
let RING_POW_1_MUL_ZPOW_NEG1 = prove
 (`!r (x:A) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_pow r x 1)
                       (group_zpow (unit_group r) y (-- &1)) =
            ring_div r x y`,
  SIMP_TAC[UNIT_GROUP_ZPOW_POW; ring_div; RING_POW_1]);;

(* (u a / b) (b / a) = u in a field.                                         *)
let FIELD_DIV_MUL_DIV_CANCEL = prove
 (`!r (u:A) a b.
        field r /\ u IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ ~(a = ring_0 r) /\ ~(b = ring_0 r)
        ==> ring_mul r (ring_div r (ring_mul r u a) b) (ring_div r b a) = u`,
  FIELD_TAC);;

(* A power of a unit of a regular prolongation times an integer power of     *)
(* another: it is a unit, and its residue is the same product of residues.   *)
let REGULAR_PROLONGATION_POW_MUL_ZPOW = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f t n j.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        f IN w /\ ~(r f = ring_0 fb) /\ t IN w /\ ~(r t = ring_0 fb)
        ==> f IN ring_carrier l /\ ~(f = ring_0 l) /\
            t IN ring_carrier l /\ ~(t = ring_0 l) /\
            r f IN ring_carrier fb /\ r t IN ring_carrier fb /\
            ring_mul l (ring_pow l f n) (group_zpow (unit_group l) t j) IN
            w /\
            r(ring_mul l (ring_pow l f n) (group_zpow (unit_group l) t j)) =
            ring_mul fb (ring_pow fb (r f) n)
                        (group_zpow (unit_group fb) (r t) j) /\
            ~(r(ring_mul l (ring_pow l f n)
                  (group_zpow (unit_group l) t j)) = ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
    CHART_FIBRE_REGPRO_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `t:B`]
    CHART_FIBRE_REGPRO_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `t:B`;
                 `j:int`] REGULAR_PROLONGATION_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; FIELD_POW_EQ_0;
               UNIT_GROUP_ZPOW_IN_CARRIER; UNIT_GROUP_ZPOW_NONZERO]);;

(* A divisor that is a combination of two divisors on a set s that holds     *)
(* the three supports has the combination of their filtered images.          *)
let FRAG_FILTER_IMAGE_COMBINE = prove
 (`!(r:A->B) (p:A->bool) s d1 d2 d3 a b y.
        d1 IN group_carrier(free_abelian_group s) /\
        d2 IN group_carrier(free_abelian_group s) /\
        d3 IN group_carrier(free_abelian_group s) /\
        (!x. x IN s
             ==> dest_frag d3 x = a * dest_frag d1 x + b * dest_frag d2 x)
        ==> dest_frag (frag_extend (frag_of o r)
               (frag_extend (\x. if p x then frag_of x else frag_0) d3)) y =
            a * dest_frag (frag_extend (frag_of o r)
               (frag_extend (\x. if p x then frag_of x else frag_0) d1)) y +
            b * dest_frag (frag_extend (frag_of o r)
               (frag_extend (\x. if p x then frag_of x else frag_0) d2)) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `d3:A frag = frag_add (frag_cmul a d1) (frag_cmul b d2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `dest_frag (d1:A frag) x = &0 /\ dest_frag (d2:A frag) x = &0 /\
      dest_frag (d3:A frag) x = &0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REWRITE_TAC[FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL; DEST_FRAG_ADD;
                DEST_FRAG_CMUL]]);;

(* A divisor whose coefficients vanish on the part of the fibre of y where   *)
(* p holds has filtered image zero at y.                                     *)
let FRAG_FILTER_IMAGE_EQ_0 = prove
 (`!(r:A->B) (p:A->bool) s d y.
        d IN group_carrier(free_abelian_group s) /\
        (!x. x IN s /\ p x /\ r x = y ==> dest_frag d x = &0)
        ==> dest_frag (frag_extend (frag_of o r)
               (frag_extend (\x. if p x then frag_of x else frag_0) d)) y =
            &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* The filtered image of the divisor of a power times an integer power.      *)
let CURVE_FILTER_IMAGE_POW_MUL_ZPOW = prove
 (`!k l (h:A->B) (r:(B->bool)->C) (p:(B->bool)->bool) f t n j d dt dg y.
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        t IN ring_carrier l /\ ~(t = ring_0 l) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w f) /\
        dt IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dt w = curve_ord l w t) /\
        dg IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag dg w =
                 curve_ord l w
                   (ring_mul l (ring_pow l f n)
                               (group_zpow (unit_group l) t j)))
        ==> dest_frag (frag_extend (frag_of o r)
               (frag_extend (\w. if p w then frag_of w else frag_0) dg)) y =
            &n * dest_frag (frag_extend (frag_of o r)
               (frag_extend (\w. if p w then frag_of w else frag_0) d)) y +
            j * dest_frag (frag_extend (frag_of o r)
               (frag_extend (\w. if p w then frag_of w else frag_0) dt)) y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRAG_FILTER_IMAGE_COMBINE THEN
  EXISTS_TAC `{w | curve_place (k:A ring,l:B ring) h w}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `t:B`; `n:num`; `j:int`] CURVE_ORD_POW_MUL_ZPOW) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reductions of a place of the level N and of the level N q             *)
(* ------------------------------------------------------------------------- *)

(* The reduction of a place w of the level N is affine iff j - a has         *)
(* positive order at w for some a in v (the laws d0_j and d0_j_pole of a     *)
(* place specialization).                                                    *)
let X0N_SP_AFFINE_IFF = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w.
        field k /\ ~(N = 0) /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w
        ==> (is_affine_geom_place k N (sp w) <=>
             ?a. a IN v /\
                 &0 < curve_ord (modular_function_field_bar k0 hq N) w
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jbar k0 hq) (laurent_const k0 a)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization] THEN STRIP_TAC THEN
  ABBREV_TAC
   `y = (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) w` THEN
  SUBGOAL_THEN
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k) y`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `modular_jq (k:A ring)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
    UNDISCH_TAC `place_spec_d0_j_pole (k:A ring) (k0:B ring) hq N v sp` THEN
    REWRITE_TAC[place_spec_d0_j_pole] THEN
    DISCH_THEN(MP_TAC o SPEC
     `w:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `modular_jq (k:A ring) IN y <=>
      &0 <= curve_ord (x0_function_field k N) y (modular_jq k)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[INT_NOT_LE; INT_NOT_LT];
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `place_spec_d0_j (k:A ring) (k0:B ring) hq N v red sp` THEN
    REWRITE_TAC[place_spec_d0_j] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `a:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(subring_generated (k0:B ring) v,k:A ring) red` THEN
      REWRITE_TAC[ring_homomorphism] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_jq (k:A ring) IN y` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `x0_function_field (k:A ring) N`;
        `laurent_const (k:A ring)`;
        `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `modular_jq (k:A ring)`; `(red:B->A) a`]
       CURVE_PLACE_MEM_OF_ORD_SUB_CONST_POS) THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION];
      ALL_TAC] THEN
    UNDISCH_TAC
     `is_affine_geom_place (k:A ring) N y \/
      curve_ord (x0_function_field k N) y (modular_jq k) < &0` THEN
    UNDISCH_TAC
     `modular_jq (k:A ring) IN y <=>
      &0 <= curve_ord (x0_function_field k N) y (modular_jq k)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[INT_NOT_LT]]);;

(* The fields of level N and N q over k0, the two maps of the level N, and   *)
(* the functions j and j(q^q).                                               *)
let X0NQ_LEVEL_FACTS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0) /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q
        ==> field_extension (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) /\
            field_extension (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) /\
            field(modular_function_field_bar k0 hq N) /\
            field(modular_function_field_bar k0 hq (N * q)) /\
            ring_homomorphism
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_alpha_bar k0 N q) /\
            ring_homomorphism
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_beta_bar k0 N q) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            modular_jnbar k0 hq q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            hecke_beta_bar k0 N q (modular_jbar k0 hq) =
            modular_jnbar k0 hq q /\
            (!a. a IN ring_carrier k0
                 ==> ~(modular_jbar k0 hq = laurent_const k0 a)) /\
            (!a. a IN ring_carrier k0
                 ==> laurent_const k0 a IN
                     ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_beta_bar k0 N q (laurent_const k0 a) =
                     laurent_const k0 a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k0,modular_function_field_bar k0 hq N)
                    (laurent_const (k0:B ring)) /\
    field_extension (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const (k0:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * q))
     (hecke_alpha_bar (k0:B ring) N q) /\
    ring_homomorphism
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * q))
     (hecke_beta_bar (k0:B ring) N q)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`hecke_alpha_bar_integral (k0:B ring) hq N q`;
      `hecke_beta_bar_integral (k0:B ring) hq N q`] THEN
    REWRITE_TAC[hecke_alpha_bar_integral; hecke_beta_bar_integral;
                GSYM modular_function_field_bar; integral_extension] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`] X0NQ_JQ_FACTS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`] X0NQ_JQ_FACTS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[hecke_beta_bar] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension];
    ASM_SMT_TAC[field_extension];
    SUBGOAL_THEN
     `hecke_beta_bar (k0:B ring) N q (modular_jq k0) IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))`
    MP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[hecke_beta_bar]];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
    UNDISCH_TAC
     `field_extension (k0,modular_function_field_bar k0 hq N)
                      (laurent_const (k0:B ring))` THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* For a place W of the level N q and a constant a: j - a has positive order *)
(* at the restriction of W along the first map of the level N iff it has     *)
(* positive order at W, and at the restriction along the second map iff      *)
(* j(q^q) - a has positive order at W.                                       *)
let X0NQ_PLACE_VALUE_TRANSFER = prove
 (`!(k0:B ring) (hq:real->B) N q W a.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0) /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        a IN ring_carrier k0
        ==> (&0 < curve_ord (modular_function_field_bar k0 hq N)
                    {x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_alpha_bar k0 N q x IN W}
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq) (laurent_const k0 a)) <=>
             &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) W
                    (ring_sub (modular_function_field_bar k0 hq (N * q))
                       (modular_jbar k0 hq) (laurent_const k0 a))) /\
            (&0 < curve_ord (modular_function_field_bar k0 hq N)
                    {x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_beta_bar k0 N q x IN W}
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq) (laurent_const k0 a)) <=>
             &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) W
                    (ring_sub (modular_function_field_bar k0 hq (N * q))
                       (modular_jnbar k0 hq q) (laurent_const k0 a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `FN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  SUBGOAL_THEN
   `ring_sub FN (modular_jbar k0 hq) (laurent_const (k0:B ring) a) IN
    ring_carrier FN`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
      `hecke_alpha_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_sub FN (modular_jbar k0 hq) (laurent_const (k0:B ring) a)`]
     CURVE_ORD_POS_PREIMAGE_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `hecke_alpha_bar (k0:B ring) N q`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[hecke_alpha_bar];
    MP_TAC(ISPECL
     [`k0:B ring`; `FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
      `hecke_beta_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_sub FN (modular_jbar k0 hq) (laurent_const (k0:B ring) a)`]
     CURVE_ORD_POS_PREIMAGE_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `hecke_beta_bar (k0:B ring) N q`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])]);;

(* At a place of the level N q the function j is regular iff j(q^q) is       *)
(* (the modular equation, through the theorem on the poles of the centres    *)
(* at the valuation ring k0).                                                *)
let X0NQ_J_MEM_IFF_JQ_MEM = prove
 (`!(k0:B ring) (hq:real->B) N q W.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (modular_jbar k0 hq IN W <=> modular_jnbar k0 hq q IN W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) (ring_carrier k0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_subring; subring_of; SUBSET_REFL] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k0
        ==> (&0 < curve_ord (modular_function_field_bar k0 hq N)
                    {x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_alpha_bar k0 N q x IN W}
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq) (laurent_const (k0:B ring) a)) <=>
             modular_jbar k0 hq IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W (modular_jbar k0 hq) = a) /\
            (&0 < curve_ord (modular_function_field_bar k0 hq N)
                    {x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_beta_bar k0 N q x IN W}
                    (ring_sub (modular_function_field_bar k0 hq N)
                       (modular_jbar k0 hq) (laurent_const k0 a)) <=>
             modular_jnbar k0 hq q IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W (modular_jnbar k0 hq q) = a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
        `hecke_alpha_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jbar (k0:B ring) hq`; `a:B`]
       CURVE_ORD_POS_RESTRICT_VALUE) THEN
      ASM_SIMP_TAC[hecke_alpha_bar];
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
        `hecke_beta_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jbar (k0:B ring) hq`; `a:B`]
       CURVE_ORD_POS_RESTRICT_VALUE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `ring_carrier (k0:B ring)`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `modular_jbar (k0:B ring) hq`] X0NQ_KRONECKER_POLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN
  POP_ASSUM(fun th -> SIMP_TAC[th]) THEN
  MESON_TAC[CURVE_EVAL_IN_CARRIER]);;

(* The two reductions of a place W of the level N q are places; the first    *)
(* is affine iff j has a value in v at W, the second iff j(q^q) has one, and *)
(* the first is affine iff the second is.                                    *)
let X0NQ_REDUCE_AFFINE_IFF = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_fst k0 hq N q sp W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_snd k0 hq N q sp W) /\
            (is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
             <=> ?a. a IN v /\
                     &0 < curve_ord (modular_function_field_bar k0 hq (N * q))
                            W (ring_sub
                                (modular_function_field_bar k0 hq (N * q))
                                (modular_jbar k0 hq) (laurent_const k0 a))) /\
            (is_affine_geom_place k N (place_spec_reduce_snd k0 hq N q sp W)
             <=> ?a. a IN v /\
                     &0 < curve_ord (modular_function_field_bar k0 hq (N * q))
                            W (ring_sub
                                (modular_function_field_bar k0 hq (N * q))
                                (modular_jnbar k0 hq q)
                                (laurent_const k0 a))) /\
            (is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
             <=> is_affine_geom_place k N
                   (place_spec_reduce_snd k0 hq N q sp W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (c /\ d /\ e) ==> a /\ b /\ c /\ d /\ e`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `FN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC
   `wa = {x | x IN ring_carrier
                (FN:(((1->num)->B)#((1->num)->B)->bool)ring) /\
              hecke_alpha_bar (k0:B ring) N q x IN W}` THEN
  ABBREV_TAC
   `wb = {x | x IN ring_carrier
                (FN:(((1->num)->B)#((1->num)->B)->bool)ring) /\
              hecke_beta_bar (k0:B ring) N q x IN W}` THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> (&0 < curve_ord (FN:(((1->num)->B)#((1->num)->B)->bool)ring) wa
                    (ring_sub FN (modular_jbar k0 hq)
                       (laurent_const (k0:B ring) a)) <=>
             &0 < curve_ord (FQ:(((1->num)->B)#((1->num)->B)->bool)ring) W
                    (ring_sub FQ (modular_jbar k0 hq) (laurent_const k0 a))) /\
            (&0 < curve_ord FN wb
                    (ring_sub FN (modular_jbar k0 hq) (laurent_const k0 a)) <=>
             &0 < curve_ord FQ W
                    (ring_sub FQ (modular_jnbar k0 hq q)
                       (laurent_const k0 a)))`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `a:B`]
      X0NQ_PLACE_VALUE_TRANSFER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `modular_jbar (k0:B ring) hq`] X0NQ_KRONECKER_POLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_THEN(LABEL_TAC "kr") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `wa:(((1->num)->B)#((1->num)->B)->bool)->bool`] X0N_SP_AFFINE_IFF) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `wb:(((1->num)->B)#((1->num)->B)->bool)->bool`] X0N_SP_AFFINE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "kr" MP_TAC THEN REMOVE_THEN "tr" MP_TAC THEN MESON_TAC[]);;

(* A place W of the level N q. If its first reduction is affine, j is        *)
(* regular at W. If not, j has a pole at W, or j and j(q^q) both have order  *)
(* zero at W. A cuspidal place has a first reduction that is not affine.     *)
let X0NQ_PLACE_DICHOTOMY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
             ==> modular_jbar k0 hq IN W) /\
            (~is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
             ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) < &0 \/
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) = &0 /\
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jnbar k0 hq q) = &0) /\
            (prolong_tuple_is_cuspidal k0 hq N q v W
             ==> ~is_affine_geom_place k N
                    (place_spec_reduce_fst k0 hq N q sp W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_REDUCE_AFFINE_IFF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    let a1 = CONJUNCT1 th and a2 = CONJUNCT1(CONJUNCT2 th)
    and a12 = CONJUNCT2(CONJUNCT2 th) in
    SUBST1_TAC a1 THEN LABEL_TAC "e12" (TRANS (SYM a1) (TRANS a12 a2))) THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "e12" (K ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jbar (k0:B ring) hq`; `a:B`]
      CURVE_PLACE_MEM_OF_ORD_SUB_CONST_POS) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `laurent_const (k0:B ring) (ring_0 k0) =
      ring_0 (FQ:(((1->num)->B)#((1->num)->B)->bool)ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN USE_THEN "e12" (fun e ->
      MP_TAC(EQ_MP (AP_TERM `(~):bool->bool` e) th))) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
      MP_TAC(SPEC `ring_0 (k0:B ring)` th1) THEN
      MP_TAC(SPEC `ring_0 (k0:B ring)` th2))) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_SUB_RZERO] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jbar (k0:B ring) hq`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jnbar (k0:B ring) hq q`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      X0NQ_J_MEM_IFF_JQ_MEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    REMOVE_THEN "e12" (K ALL_TAC) THEN
    REWRITE_TAC[PROLONG_TUPLE_IS_CUSPIDAL] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[INT_NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The second divisor law for one function, by compensation                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_DIVISOR_LAW_SND_OF_COMPENSATOR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
     (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 f D y tf.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        prolong_tuple_divisor_law_snd k k0 hq q N sp kr
          (redbar,iota,(w1,r1),(w2,r2)) /\
        f IN w2 /\ ~(r2 f = ring_0(x0_function_field_full kr N)) /\
        D IN group_carrier(free_abelian_group
              {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W}) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> dest_frag D W =
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W f) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N y) = y) /\
        tf IN w2 /\ ~(r2 tf = ring_0(x0_function_field_full kr N)) /\
        (tf IN w1 ==> r1 tf = ring_0(x0_function_field_full kr N)) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_strict_snd k k0 hq N q sp W /\
             place_spec_reduce_snd k0 hq N q sp W = y
             ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W tf =
                 &0) /\
        curve_ord (x0_function_field k N) y (iota(r2 tf)) = &0
        ==> dest_frag
             (frag_extend (frag_of o place_spec_reduce_snd k0 hq N q sp)
               (frag_extend
                 (\W. if place_spec_strict_snd k k0 hq N q sp W
                      then frag_of W else frag_0) D)) y =
            curve_ord (x0_function_field k N) y (iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "hi" (el 2 ths) THEN LABEL_TAC "rp1" (el 4 ths) THEN
    LABEL_TAC "rp2" (el 5 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `fb = x0_function_field_full (kr:C ring) N` THEN
  (* f and tf: in the field, not zero; their residues *)
  MP_TAC(ISPECL
   [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `f:((1->num)->B)#((1->num)->B)->bool`;
    `tf:((1->num)->B)#((1->num)->B)->bool`; `0`; `&0:int`]
   REGULAR_PROLONGATION_POW_MUL_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5])) THEN
  (* the compensation in the first ring *)
  MP_TAC(SPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `kr:C ring`; `res:B->C`; `redbar:C->A`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `tf:((1->num)->B)#((1->num)->B)->bool`;
    `f:((1->num)->B)#((1->num)->B)->bool`]
   X0NQ_POWER_TIMES_UNIT_POWER_FST_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `j:int`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `gx = ring_mul FQ
          (ring_pow FQ (f:((1->num)->B)#((1->num)->B)->bool) n)
          (group_zpow (unit_group FQ) tf j)` THEN
  (* gx in the second ring; the order of its second residue at y *)
  MP_TAC(ISPECL
   [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `f:((1->num)->B)#((1->num)->B)->bool`;
    `tf:((1->num)->B)#((1->num)->B)->bool`; `n:num`; `j:int`]
   REGULAR_PROLONGATION_POW_MUL_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(fun eq -> MP_TAC(REWRITE_RULE[SYM eq] (ISPECL
   [`fb:(((1->num)->C)#((1->num)->C)->bool)ring`; `k:A ring`;
    `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `(r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)) f`;
    `(r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)) tf`; `n:num`; `j:int`]
   CURVE_ORD_HOMOMORPHISM_POW_MUL_ZPOW))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "og") THEN
  (* gx lies in the field and is not zero *)
  MP_TAC(ISPECL
   [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `gx:((1->num)->B)#((1->num)->B)->bool`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  (* the divisors of tf and gx *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `gx:((1->num)->B)#((1->num)->B)->bool` th) THEN
    MP_TAC(SPEC `tf:((1->num)->B)#((1->num)->B)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `dt:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dt") (K ALL_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `dg:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dg") (K ALL_TAC)))) THEN
  (* the second divisor law of the model at gx *)
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`gx:((1->num)->B)#((1->num)->B)->bool`;
    `dg:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
   GEN_REWRITE_RULE I [PROLONG_TUPLE_DIVISOR_LAW_SND]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "law") THEN
  (* the filtered images *)
  MP_TAC(ISPECL
   [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`;
    `place_spec_reduce_snd (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `place_spec_strict_snd (k:A ring) (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `f:((1->num)->B)#((1->num)->B)->bool`;
    `tf:((1->num)->B)#((1->num)->B)->bool`; `n:num`; `j:int`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `dt:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `dg:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_FILTER_IMAGE_POW_MUL_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`place_spec_reduce_snd (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `place_spec_strict_snd (k:A ring) (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `{W | curve_place
           (k0:B ring,FQ:(((1->num)->B)#((1->num)->B)->bool)ring)
           (laurent_const k0) W}`;
    `dt:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   FRAG_FILTER_IMAGE_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; INT_EQ_MUL_LCANCEL;
              INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := mg_x0model_compensate_saved_interface;;
type_invention_error := mg_x0model_compensate_saved_tie;;
