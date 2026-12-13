(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE TROPICAL LEMMA FOR THE  *)
(* KERNEL OF THE SPECIALIZATION OVER A RESIDUE CURVE OF GENUS 0.             *)
(*                                                                           *)
(* Setting: a covering curve_two_component_covering (k,l) h (v,abv,pv)       *)
(* (fb,s) (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m              *)
(* (adom,t1,t2,q,wd) (xs,xt) of FLT/mg_cover_defs.ml whose residue           *)
(* curve fb has genus 0, with a coordinate datum (t,ys,ts) and the group K0  *)
(* of FLT/mg_cover_k0.ml (the good classes of Pic0 l with trivial            *)
(* specialization). p is a prime, and the residue curve has characteristic   *)
(* p. Nothing is special to modular curves.                                  *)
(*                                                                           *)
(* THE NODE ORDERS. For a function f of l and a scaling c of f on the first  *)
(* chart (c f integral with nonzero residue) the orders of the residue       *)
(* r1 (c f) at the nodes xs e do not depend on c; they add under products    *)
(* and are multiplied by n under n-th powers (REGULAR_PROLONGATION_SCALING_  *)
(* MUL, _POW, _INV and _MUL_ORD, _POW_ORD, _INV_ORD).                        *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  CURVE_COVER_ANNULUS_SLOPES: for a function without poles on the annulus  *)
(*     e, with scalings ca, cb on the two charts, node orders a, b and lmb   *)
(*     = log |ca| - log |cb|: lmb + b log |q e| <= 0 and a log |q e| <= lmb, *)
(*     with equality in the first only if the function has no zero on the    *)
(*     annulus, and then a + b = 0.                                          *)
(*  CURVE_COVER_RESIDUE_ROOT: on the residue curve of genus 0 a function     *)
(*     with divisor n dr, dr of degree 0, is an n-th power.                  *)
(*  CURVE_COVER_K0_ROOT_GOOD: K0 IS p-SATURATED IN THE GOOD CLASSES: if d    *)
(*     is admissible and the class of p d lies in K0, so does the class of   *)
(*     d (genus 0, characteristic p: the p-th power is injective on the      *)
(*     constants, FIELD_CHAR_POW_INJ).                                       *)
(*  CURVE_COVER_TROPICAL_EFFECTIVE: a function with divisor p ee - dn, ee    *)
(*     effective, dn good with reductions of the degrees p t and 0, t < m,   *)
(*     whose node orders on the first chart are divisible by p: ee lies on   *)
(*     the first chart and its reduction has degree t.                       *)
(*  CURVE_COVER_TROPICAL: THE TROPICAL LEMMA: dw of degree 0, da admissible  *)
(*     with class in K0, gw with divisor p dw - da and node orders divisible *)
(*     by p: the class of dw lies in K0. CURVE_COVER_K0_TROPICAL_LEMMA: the  *)
(*     same with da = (the fibre divisor of p w) - base.                     *)
(*  CURVE_COVER_K0_AUTOMORPHISM_ROOT: for a semilinear pair of the datum     *)
(*     that keeps the integers of the first chart and their residues, and a  *)
(*     class w with p w in K0: p (s w) lies in K0 and s w - w lies in K0.    *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS; 1 the slopes along an annulus; 2 roots on       *)
(* the residue curve; 3 K0 is p-saturated; 4 the tropical lemma; 5           *)
(* semilinear pairs.                                                         *)
(*                                                                           *)
(* The one needs line is read as in a fresh load of that file. The text is   *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

let mg_cover_trop_saved_tie = !type_invention_error;;
(* The one needs line is read as in a fresh load of that file.               *)
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := true;;

let mg_cover_trop_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas (none of them uses a covering).                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scalings of a product, of a power and of an inverse on one chart: if c f  *)
(* and c' f' are integral with nonzero residues, so are (c c') (f f'),       *)
(* c^n f^n and (1/c) (1/f), with the product, the power and the inverse of   *)
(* the residues.                                                             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_MUL = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f f' c c'.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN ring_carrier l /\ f' IN ring_carrier l /\
        c IN ring_carrier k /\ c' IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb) /\
        ring_mul l (h c') f' IN w /\ ~(r(ring_mul l (h c') f') = ring_0 fb)
        ==> ring_mul l (h(ring_mul k c c')) (ring_mul l f f') IN w /\
            r(ring_mul l (h(ring_mul k c c')) (ring_mul l f f')) =
            ring_mul fb (r(ring_mul l (h c) f)) (r(ring_mul l (h c') f')) /\
            ~(r(ring_mul l (h(ring_mul k c c')) (ring_mul l f f')) =
              ring_0 fb)`,
  let lemma = prove
   (`!(r:B ring) a b x y.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r x y) =
            ring_mul r (ring_mul r a x) (ring_mul r b y)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ h c' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B)(ring_mul k c c')) (ring_mul l f f') =
    ring_mul l (ring_mul l (h c) f) (ring_mul l (h c') f')`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B)(ring_mul k c c') = ring_mul l (h c) (h c')`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0]);;

let REGULAR_PROLONGATION_SCALING_POW = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f c n.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> ring_mul l (h(ring_pow k c n)) (ring_pow l f n) IN w /\
            r(ring_mul l (h(ring_pow k c n)) (ring_pow l f n)) =
            ring_pow fb (r(ring_mul l (h c) f)) n /\
            ~(r(ring_mul l (h(ring_pow k c n)) (ring_pow l f n)) =
              ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B)(ring_pow k c n)) (ring_pow l f n) =
    ring_pow l (ring_mul l (h c) f) n`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B)(ring_pow k c n) = ring_pow l (h c) n`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0]);;

let REGULAR_PROLONGATION_SCALING_INV = prove
 (`!k l (h:A->B) v (fb:C ring) s w r f c.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> ring_mul l (h(ring_inv k c)) (ring_inv l f) IN w /\
            r(ring_mul l (h(ring_inv k c)) (ring_inv l f)) =
            ring_inv fb (r(ring_mul l (h c) f)) /\
            ~(r(ring_mul l (h(ring_inv k c)) (ring_inv l f)) = ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B)(ring_inv k c)) (ring_inv l f) =
    ring_inv l (ring_mul l (h c) f)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B)(ring_inv k c) = ring_inv l (h c)` SUBST1_TAC THENL
     [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_INV_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul l ((h:A->B) c) f` THEN
  SUBGOAL_THEN `~(x:B = ring_0 l) /\ ring_inv l x IN w` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:B` o el 4 o CONJUNCTS o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul fb ((r:B->C) x) (r(ring_inv l x)) = ring_1 fb`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul fb ((r:B->C) x) (r(ring_inv l x)) =
      r(ring_mul l x (ring_inv l x))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (x:B) (ring_inv l x) = ring_1 l` SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul fb ((r:B->C) x) (r(ring_inv l x)) = ring_1 fb` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_SMT_TAC[field]]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of the image sg x of a function under a semilinear            *)
(* automorphism is the image of the divisor of x                             *)
(* (FLT/jzerogaloisrep.ml, which this file does not load, has the            *)
(* same statement as CURVE_ORD_IMAGE_DIVISOR).                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_IMAGE_ORD = prove
 (`!k l (h:A->B) sg tg d x.
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        x IN ring_carrier l /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w x)
        ==> !w. curve_place (k,l) h w
                ==> dest_frag (frag_extend (frag_of o IMAGE sg) d) w =
                    curve_ord l w (sg x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `sg':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (sg:B->B)`)) THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (sg':B->B) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`sg:B->B`; `tg:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `w = IMAGE (sg:B->B) (IMAGE sg' w)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `sg':B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `d:(B->bool)frag`; `IMAGE (sg':B->B) w`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `IMAGE (sg':B->B) w`; `x:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of positive integer weights n i times reals y i with         *)
(* lq < y i < 0 lies between (the sum of the weights) * lq and 0, and is 0   *)
(* only for the empty sum.                                                   *)
(* ------------------------------------------------------------------------- *)

let SUM_INT_WEIGHTS_BETWEEN = prove
 (`!(u:K->bool) (n:K->int) (y:K->real) lq.
        FINITE u /\
        (!i. i IN u ==> &0 < n i /\ lq < y i /\ y i < &0)
        ==> sum u (\i. real_of_int(n i) * y i) <= &0 /\
            real_of_int(isum u n) * lq <=
            sum u (\i. real_of_int(n i) * y i) /\
            (sum u (\i. real_of_int(n i) * y i) = &0 ==> u = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:K. i IN u
          ==> real_of_int(n i) * y i < &0 /\
              real_of_int(n i) * lq <= real_of_int(n i) * y i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`real_of_int((n:K->int) i)`; `--((y:K->real) i)`]
        REAL_LT_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\i:K. real_of_int(n i) * y i`; `\i:K. &0`; `u:K->bool`]
      SUM_LE) THEN
    ASM_SIMP_TAC[SUM_0; REAL_LT_IMP_LE];
    REWRITE_TAC[int_isum; GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[];
    ASM_CASES_TAC `u:K->bool = {}` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\i:K. real_of_int(n i) * y i`; `\i:K. &0`; `u:K->bool`]
      SUM_LT_ALL) THEN
    ASM_SIMP_TAC[SUM_0] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A multiple of an element of a free abelian group.                         *)
(* An effective divisor of degree 0 on a curve whose places have degree 1    *)
(* is 0.                                                                     *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_FRAG_CMUL = prove
 (`!(s:A->bool) n x.
        x IN group_carrier(free_abelian_group s)
        ==> frag_cmul n x IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (x:A frag)` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_CMUL]);;

let CURVE_DIVISOR_DEGREE_NONNEG_EQ_0 = prove
 (`!k l (h:A->B) d.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!w. curve_place (k,l) h w ==> &0 <= dest_frag d w) /\
        curve_divisor_degree (k,l) h d = &0
        ==> !w. dest_frag d w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B->bool` THEN
  SUBGOAL_THEN
   `!x. x IN frag_support (d:(B->bool)frag) ==> curve_place (k,l) (h:A->B) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w:B->bool. dest_frag (d:(B->bool)frag) w *
                 &(curve_place_degree (k,l) (h:A->B) w)`;
    `frag_support (d:(B->bool)frag)`] ISUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; GSYM curve_divisor_degree] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN
  ASM_CASES_TAC `(w:B->bool) IN frag_support (d:(B->bool)frag)` THENL
   [ASM_SIMP_TAC[INT_MUL_RID];
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of two elements of a free abelian group; the n-th power of a      *)
(* class of Pic0 is the class of n times the divisor.                        *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_FRAG_ADD = prove
 (`!(s:A->bool) x y.
        x IN group_carrier(free_abelian_group s) /\
        y IN group_carrier(free_abelian_group s)
        ==> frag_add x y IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (x:A frag) UNION frag_support y` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_ADD; UNION_SUBSET]);;

let CURVE_PIC0_POW_CMUL = prove
 (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) n =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_cmul (&n) d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM GROUP_NPOW] THEN
  MATCH_MP_TAC CURVE_PIC0_ZPOW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The orders of the residues of the scalings of a product, a power and an   *)
(* inverse at a place y of the residue curve.                                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SCALING_MUL_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r kb (hb:D->C) y f f' c c'.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) hb y /\
        f IN ring_carrier l /\ f' IN ring_carrier l /\
        c IN ring_carrier k /\ c' IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb) /\
        ring_mul l (h c') f' IN w /\ ~(r(ring_mul l (h c') f') = ring_0 fb)
        ==> curve_ord fb y
             (r(ring_mul l (h(ring_mul k c c')) (ring_mul l f f'))) =
            curve_ord fb y (r(ring_mul l (h c) f)) +
            curve_ord fb y (r(ring_mul l (h c') f'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`; `f':B`; `c:A`; `c':A`]
   REGULAR_PROLONGATION_SCALING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(ISPECL [`kb:D ring`; `fb:C ring`; `hb:D->C`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REGULAR_PROLONGATION_HOM_FACTS]);;

let REGULAR_PROLONGATION_SCALING_POW_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r kb (hb:D->C) y f c n.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) hb y /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> curve_ord fb y
             (r(ring_mul l (h(ring_pow k c n)) (ring_pow l f n))) =
            &n * curve_ord fb y (r(ring_mul l (h c) f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`; `c:A`; `n:num`]
   REGULAR_PROLONGATION_SCALING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(ISPECL [`kb:D ring`; `fb:C ring`; `hb:D->C`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REGULAR_PROLONGATION_HOM_FACTS]);;

let REGULAR_PROLONGATION_SCALING_INV_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r kb (hb:D->C) y f c.
        field_extension (k,l) h /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_place (kb,fb) hb y /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ring_mul l (h c) f IN w /\ ~(r(ring_mul l (h c) f) = ring_0 fb)
        ==> curve_ord fb y
             (r(ring_mul l (h(ring_inv k c)) (ring_inv l f))) =
            --(curve_ord fb y (r(ring_mul l (h c) f)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`; `c:A`]
   REGULAR_PROLONGATION_SCALING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(ISPECL [`kb:D ring`; `fb:C ring`; `hb:D->C`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REGULAR_PROLONGATION_HOM_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of two classes of Pic0 is the class of the difference of     *)
(* the divisors.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_DIV_COSET = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0
        ==> group_div (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) e) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_sub d e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:(B->bool)frag`]
    CURVE_PIC0_COSET_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `frag_neg (e:(B->bool)frag)`] CURVE_PIC0_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_NEG; INT_NEG_0] THEN
    UNDISCH_TAC
     `(e:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (d:A frag) (frag_neg e) = frag_sub d e`]]);;

(* ------------------------------------------------------------------------- *)
(* In a field of prime characteristic p the p-th power is injective.         *)
(* ------------------------------------------------------------------------- *)

let FIELD_CHAR_POW_INJ = prove
 (`!(r:C ring) p x y.
        field r /\ prime p /\ ring_char r = p /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_pow r x p = ring_pow r y p
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:C ring` RING_MONOMORPHISM_FROBENIUS) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:C`; `y:C`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The depth of a place of an annulus: log |q| < log |t(P)| < 0 for the      *)
(* parameter t and the modulus q <> 0.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_DEPTH_LOG = prove
 (`!k l (h:A->B) v (abv:A->real) dom t q P.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\ P IN dom
        ==> log(abv q) < log(abv(curve_eval (k,l) h P t)) /\
            log(abv(curve_eval (k,l) h P t)) < &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P t` THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN
    X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) (el 5 ths)) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(abv:A->real) d < &1` ASSUME_TAC THENL
   [ASM_CASES_TAC `d:A = ring_0 k` THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_LT_01]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `d:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real)(ring_mul k c d) = abv c * abv d /\
                &0 < abv(ring_mul k c d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL];
      MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(abv:A->real) c`; `(abv:A->real) d`; `&1`]
      REAL_LT_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    MP_TAC(ISPECL [`(abv:A->real) c`; `&1`] LOG_MONO_LT_IMP) THEN
    ASM_REWRITE_TAC[LOG_1]]);;

(* ========================================================================= *)
(* 1. THE SLOPES OF A FUNCTION ALONG AN ANNULUS.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let f have no pole on the annulus e, with scalings ca, cb on the two      *)
(* charts, node orders a = ord_(xs e) r1(ca f), b = ord_(xt e) r2(cb f) and  *)
(* lmb = log |ca| - log |cb|. Then lmb + b log |q e| <= 0 and a log |q e|    *)
(* <= lmb; and if lmb + b log |q e| = 0, f has no zero on the annulus and    *)
(* a + b = 0. (The two-end sums of the annulus, with the zeros of f at       *)
(* depths strictly between 0 and - log |q e|.)                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e f ca cb.
           e < m /\ f IN ring_carrier l /\ ~(f = ring_0 l) /\
           ca IN ring_carrier k /\ cb IN ring_carrier k /\
           ring_mul l (h ca) f IN w1 /\
           ~(r1(ring_mul l (h ca) f) = ring_0 fb) /\
           ring_mul l (h cb) f IN w2 /\
           ~(r2(ring_mul l (h cb) f) = ring_0 fb) /\
           (!P. P IN adom e ==> &0 <= curve_ord l P f)
           ==> (log(abv ca) - log(abv cb)) +
               real_of_int(curve_ord fb (xt e) (r2(ring_mul l (h cb) f))) *
               log(abv(q e)) <= &0 /\
               real_of_int(curve_ord fb (xs e) (r1(ring_mul l (h ca) f))) *
               log(abv(q e)) <= log(abv ca) - log(abv cb) /\
               ((log(abv ca) - log(abv cb)) +
                real_of_int(curve_ord fb (xt e) (r2(ring_mul l (h cb) f))) *
                log(abv(q e)) = &0
                ==> (!P. P IN adom e ==> curve_ord l P f = &0) /\
                    curve_ord fb (xs e) (r1(ring_mul l (h ca) f)) +
                    curve_ord fb (xt e) (r2(ring_mul l (h cb) f)) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `f:B`; `ca:A`; `cb:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(LABEL_TAC "tes" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  FIRST_ASSUM(LABEL_TAC "apl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o C MP (ASSUME `(e:num) < m`) o
    SPEC `e:num` o MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  MP_TAC(SPEC `f:B` (REWRITE_RULE[curve_has_principal_divisors]
    (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `ps = {P | P IN (adom:num->(B->bool)->bool) e /\
              ~(curve_ord l P (f:B) = &0)}` THEN
  SUBGOAL_THEN
   `!P. P IN ps <=>
        P IN (adom:num->(B->bool)->bool) e /\ ~(curve_ord l P (f:B) = &0)`
  (LABEL_TAC "psm") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ps:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (df:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
    USE_THEN "psm" (fun th -> REWRITE_TAC[SUBSET; th]) THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [REMOVE_THEN "apl" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "tes" (MP_TAC o SPECL
   [`e:num`; `f:B`; `ca:A`; `cb:A`; `ps:(B->bool)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
  MP_TAC(ISPECL
   [`ps:(B->bool)->bool`; `\P:B->bool. curve_ord l P (f:B)`;
    `\P:B->bool.
        log((abv:A->real)(curve_eval (k,l) (h:A->B) P (t1 (e:num))))`;
    `log((abv:A->real)(q (e:num)))`] SUM_INT_WEIGHTS_BETWEEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x:int`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CURVE_ANNULUS_DEPTH_LOG THEN
      MAP_EVERY EXISTS_TAC
       [`v:A->bool`; `(adom:num->(B->bool)->bool) e`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "b1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "b2" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[int_add_th] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "s3"))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "s1" ACCEPT_TAC;
    USE_THEN "s2" MP_TAC THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    USE_THEN "s3" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC `ps:(B->bool)->bool = {}` THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      USE_THEN "psm" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "b1" (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[ISUM_CLAUSES]]]);;

(* ========================================================================= *)
(* 2. THE RESIDUE CURVE OF GENUS 0: ROOTS OF FUNCTIONS.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On a residue curve of genus 0 a function whose divisor is n times a       *)
(* divisor dr of degree 0 is the n-th power of a function with divisor dr    *)
(* (Pic0 is trivial and the constants are algebraically closed).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n gr dr.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     ~(n = 0) /\ gr IN ring_carrier fb /\ ~(gr = ring_0 fb) /\
     dr IN group_carrier
            (free_abelian_group
              {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y}) /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I dr = &0 /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
          ==> curve_ord fb y gr = &n * dest_frag dr y)
     ==> ?yr. yr IN ring_carrier fb /\ ~(yr = ring_0 fb) /\
              gr = ring_pow fb yr n /\
              !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                  ==> curve_ord fb y yr = dest_frag dr y`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 n0 gc gn dc dd0 ord" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 7 ths; el 8 ths; el 9 ths; el 10 ths] THEN
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE th) THEN
    LABEL_TAC "rc" (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th)) THEN
  SUBGOAL_THEN
   `right_coset
     (free_abelian_group
       {w | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w})
     (curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I INTER
      {e | curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I e =
           &0}) dr IN
    group_carrier(curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `dr:(C->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
   CURVE_PIC0_TRIVIAL_GENUS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[trivial_group] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `n:num`; `gr:C`; `dr:(C->bool)frag`] CURVE_PIC0_EQ_ID_EXISTS_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `u:C` THEN STRIP_TAC THEN
    EXISTS_TAC `u:C` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "rc" (MP_TAC o SPEC `u:C`) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yr:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `yr:C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "ord" (MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `yr:C`; `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. K0 IS p-SATURATED IN THE GOOD CLASSES.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over a residue curve of genus 0 and of characteristic p: if d is          *)
(* admissible and the class of p d lies in K0, the class of d lies in K0.    *)
(* (The gluing datum of p d is glued principal by functions gg1, gg2 with    *)
(* equal values at the node pairs; they are p-th powers y1^p, y2^p of        *)
(* functions with the divisors of the two reductions of d; the values of     *)
(* y1, y2 at the node pairs have equal p-th powers, so they are equal.)      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_ROOT_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     prime p /\ ring_char fb = p /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
     right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {c | curve_divisor_degree (k,l) h c = &0})
       (frag_cmul (&p) d) IN
     curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))
     ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {c | curve_divisor_degree (k,l) h c = &0}) d IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and c1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`]
  and c2 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`]
  and kf =
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`] in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 pp pc adm pk" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 7 ths; el 8 ths; el 12 ths] THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) THEN
    LABEL_TAC "k0a" (MATCH_MP CURVE_COVER_K0_ADMISSIBLE th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th) THEN
    LABEL_TAC "gia" (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)) THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o REWRITE_RULE[curve_cover_admissible])
  THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier(free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s)
      (dom1:(B->bool)->bool,pm1) (dom2,pm2) (frag_cmul (&p) d)`
  (LABEL_TAC "admp") THENL
   [REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_CMUL;
                CURVE_DIVISOR_DEGREE_CMUL] THEN
    ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_CMUL; INT_MUL_RZERO];
    ALL_TAC] THEN
  USE_THEN "k0a" (fun th -> USE_THEN "admp" (fun a ->
    USE_THEN "pk" (MP_TAC o REWRITE_RULE[MATCH_MP th a]))) THEN
  USE_THEN "cov" (fun c -> DISCH_THEN(fun gl -> MP_TAC
   (MATCH_MP CURVE_COVER_GLUE_PRINCIPAL_FUNCTIONS (CONJ c gl)))) THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_CMUL; DEST_FRAG_CMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg1:C` (X_CHOOSE_THEN `gg2:C` MP_TAC)) THEN
  INTRO_TAC "g1c g1n g2c g2n gord gnod" THEN
  MP_TAC(ISPECL c1 COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL c2 COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `gg1:C`;
          `curve_chart_reduction (dom1,pm1:(B->bool)->(C->bool))
             (d:(B->bool)frag)`]) CURVE_COVER_RESIDUE_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "y1c" (el 0 ths) THEN LABEL_TAC "y1n" (el 1 ths) THEN
    LABEL_TAC "y1p" (el 2 ths) THEN LABEL_TAC "y1o" (el 3 ths))) THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `gg2:C`;
          `curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
             (d:(B->bool)frag)`]) CURVE_COVER_RESIDUE_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:C` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "y2c" (el 0 ths) THEN LABEL_TAC "y2n" (el 1 ths) THEN
    LABEL_TAC "y2p" (el 2 ths) THEN LABEL_TAC "y2o" (el 3 ths))) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                        ((xs:num->C->bool) e) /\
            curve_place (subfield_generated fb (IMAGE s v),fb) I
                        ((xt:num->C->bool) e) /\
            (y1:C) IN xs e /\ (y2:C) IN xt e /\
            ~(curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) y1 =
              ring_0 fb) /\
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) y1 =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (xt e) y2`
  (LABEL_TAC "nod") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e) /\
      curve_place (subfield_generated fb (IMAGE s v),fb) I
                  ((xt:num->C->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_ord fb ((xs:num->C->bool) e) (y1:C) = &0 /\
      curve_ord fb ((xt:num->C->bool) e) (y2:C) = &0`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL (c1 @ [`(xs:num->C->bool) e`])
        COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      MP_TAC(ISPECL (c2 @ [`(xt:num->C->bool) e`])
        COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y1:C) IN (xs:num->C->bool) e /\ (y2:C) IN xt e`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(ISPECL kf CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL (kf @ [`(xs:num->C->bool) e`; `y1:C`])
        CURVE_EVAL_NONZERO) THEN
      ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      ALL_TAC] THEN
    MATCH_MP_TAC FIELD_CHAR_POW_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `p:num`] THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER; RING_CHAR_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL (kf @ [`(xs:num->C->bool) e`; `y1:C`; `p:num`])
      CURVE_EVAL_POW) THEN
    MP_TAC(ISPECL (kf @ [`(xt:num->C->bool) e`; `y2:C`; `p:num`])
      CURVE_EVAL_POW) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REMOVE_THEN "y1p" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "y2p" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "gnod" (MP_TAC o SPEC `e:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "k0a" (fun th -> USE_THEN "adm" (fun a ->
    REWRITE_TAC[MATCH_MP th a])) THEN
  REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "gia" (fun th -> USE_THEN "adm" (MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`y1:C`; `y2:C`;
    `\pr:(C->bool)#(C->bool).
        curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                   (FST pr) (y1:C)`;
    `\pr:(C->bool)#(C->bool).
        curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                   (SND pr) (y2:C)`] THEN
  REWRITE_TAC[curve_cover_glue; FORALL_IN_CURVE_COVER_NODES; I_THM] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  REMOVE_THEN "nod" (STRIP_ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o
    SPEC `e:num`) THEN
  SUBGOAL_THEN
   `(I(curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((xs:num->C->bool) e) (y1:C)) = y1 \/
     ~(ring_inv fb (ring_sub fb
         (I(curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) y1))
         y1) IN xs e)) /\
    (I(curve_eval (subfield_generated fb (IMAGE s v),fb) I
        ((xt:num->C->bool) e) (y2:C)) = y2 \/
     ~(ring_inv fb (ring_sub fb
         (I(curve_eval (subfield_generated fb (IMAGE s v),fb) I (xt e) y2))
         y2) IN xt e))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_EVAL_NEAR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && free_in `xt:num->C->bool` (rand(concl th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subfield_generated fb (IMAGE (s:A->C) v))
      (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                  ((xs:num->C->bool) e) (y1:C))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; CURVE_EVAL_IN_CARRIER;
                 CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ring_div; RING_MUL_RINV;
               CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBFIELD_GENERATED))] THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_CURVE_COVER_NODES] THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* 4. THE TROPICAL LEMMA.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The effective case. Let gq have the divisor p ee - dn with ee effective   *)
(* and dn good with reductions of the degrees p t and 0, where t < m; let c  *)
(* be a scaling of gq on the first chart such that p divides the orders of   *)
(* the residue at all the nodes xs e. Then ee has no place outside the       *)
(* domain of the first chart, and its reduction there has degree t.          *)
(* (With a scaling c2 on the second chart, node orders a e, b e and lmb =    *)
(* log |c| - log |c2|: the sum of the a e is p (t - n1), the sum of the b e  *)
(* is - p n2, with n1, n2 >= 0 the degrees of the reductions of ee. lmb > 0  *)
(* makes every b e positive; lmb < 0 makes every a e positive, so at least   *)
(* p, and their sum at least p m > p t; lmb = 0 makes every b e = 0, then    *)
(* ee has no place on the annuli and on the second chart, and a e = 0.)      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TROPICAL_EFFECTIVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t p ee dn gq c.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     t < m /\ prime p /\
     ee IN group_carrier(free_abelian_group {P | curve_place (k,l) h P}) /\
     (!P. curve_place (k,l) h P ==> &0 <= dest_frag ee P) /\
     curve_cover_good_divisor (dom1,dom2) dn /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom1,pm1) dn) = &p * &t /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom2,pm2) dn) = &0 /\
     gq IN ring_carrier l /\ ~(gq = ring_0 l) /\
     (!P. curve_place (k,l) h P
          ==> curve_ord l P gq = &p * dest_frag ee P - dest_frag dn P) /\
     c IN ring_carrier k /\ ring_mul l (h c) gq IN w1 /\
     ~(r1(ring_mul l (h c) gq) = ring_0 fb) /\
     (!e. e < m
          ==> (&p) divides curve_ord fb (xs e) (r1(ring_mul l (h c) gq)))
     ==> (!P. curve_place (k,l) h P /\ ~(P IN dom1)
              ==> dest_frag ee P = &0) /\
         curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom1,pm1) ee) = &t`,
  let rl1 = prove
   (`!x lq c:real. lq < &0 /\ x * lq <= c /\ c < &0 ==> &0 < x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`--x:real`; `--lq:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC)
  and rl2 = prove
   (`!x lq:real. lq < &0 /\ x * lq <= &0 ==> &0 <= x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`--x:real`; `--lq:real`] REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC)
  and rp1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`]
  and rp2 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] in
  let c1 =
   rp1 @ [`dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
          `pm1:(B->bool)->(C->bool)`]
  and c2 =
   rp2 @ [`dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
          `pm2:(B->bool)->(C->bool)`] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov tm pp ec en dng dn1 dn2 gc gn gord sc sw sr sdiv" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_ISUM_NODES th) THEN
    LABEL_TAC "plc" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "mod" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS th) THEN
    LABEL_TAC "gann"
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS th) THEN
    LABEL_TAC "apl"
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th) THEN
    LABEL_TAC "slo" (MATCH_MP CURVE_COVER_ANNULUS_SLOPES th)) THEN
  SUBGOAL_THEN
   `(!P. P IN dom1 ==> curve_place (k,l) (h:A->B) P) /\
    (!P. P IN dom2 ==> curve_place (k,l) (h:A->B) P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dp1") (LABEL_TAC "dp2")) THENL
   [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~({e:num | e < m} = {})` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; NOT_FORALL_THM] THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (rp1 @ [`gq:B`; `c:A`])
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (rp2 @ [`gq:B`]) REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `dg = frag_sub (frag_cmul (&p) ee) (dn:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `(dg:(B->bool)frag) IN
    group_carrier(free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [EXPAND_TAC "dg" THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_CMUL THEN ASM_REWRITE_TAC[];
      USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c0 P. c0 IN ring_carrier k /\ ~(c0 = ring_0 k) /\
           curve_place (k,l) (h:A->B) P
           ==> dest_frag (dg:(B->bool)frag) P =
               curve_ord l P (ring_mul l (h c0) gq)`
  (LABEL_TAC "sm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c0:A`;
                   `gq:B`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "dg" THEN REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_ord l P (gq:B) = &p * dest_frag ee P /\
              &0 <= dest_frag ee P`
  (LABEL_TAC "anz") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "apl" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "gann" (MP_TAC o SPECL
     [`dn:(B->bool)frag`; `e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INT_SUB_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `n1 = curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           (curve_chart_reduction (dom1,pm1:(B->bool)->(C->bool))
             (ee:(B->bool)frag))` THEN
  ABBREV_TAC
   `n2 = curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           (curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
             (ee:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_chart_reduction (dom1,pm1:(B->bool)->(C->bool))
        (dg:(B->bool)frag)) = &p * n1 - &p * &t /\
    curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
      (curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool)) dg) = &p * n2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dg" THEN
    REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_CMUL;
                CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL] THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `na = \e:num. curve_ord fb ((xs:num->C->bool) e)
                   ((r1:B->C)(ring_mul l (h(c:A)) gq))` THEN
  ABBREV_TAC
   `nb = \e:num. curve_ord fb ((xt:num->C->bool) e)
                   ((r2:B->C)(ring_mul l (h(c2:A)) gq))` THEN
  MP_TAC(ISPECL (c1 @ [`dg:(B->bool)frag`; `ring_mul l ((h:A->B) c) gq`])
    COMPONENT_CHART_REDUCTION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "a1") THEN
  MP_TAC(ISPECL (c2 @ [`dg:(B->bool)frag`; `ring_mul l ((h:A->B) c2) gq`])
    COMPONENT_CHART_REDUCTION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "a2") THEN
  MP_TAC(ISPECL (c1 @ [`ee:(B->bool)frag`])
    COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL (c2 @ [`ee:(B->bool)frag`])
    COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
                 `ee:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
  MP_TAC(ISPECL [`dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
                 `ee:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "nn2") THEN
  DISCH_THEN(LABEL_TAC "nn1") THEN
  SUBGOAL_THEN `&0 <= n1:int /\ &0 <= n2:int` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n1"; "n2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_DEGREE_NONNEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &p * n1:int /\ &0 <= &p * n2:int` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  ABBREV_TAC `lmb = log((abv:A->real) c) - log(abv(c2:A))` THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> log((abv:A->real)(q e)) < &0 /\
            lmb + real_of_int((nb:num->int) e) * log(abv(q e)) <= &0 /\
            real_of_int((na:num->int) e) * log(abv(q e)) <= lmb /\
            (lmb + real_of_int(nb e) * log(abv(q e)) = &0
             ==> (!P. P IN (adom:num->(B->bool)->bool) e
                      ==> curve_ord l P (gq:B) = &0) /\
                 na e + nb e = &0)`
  (LABEL_TAC "sl") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REMOVE_THEN "mod" (MP_TAC o SPEC `e:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["na"; "nb"; "lmb"] THEN REWRITE_TAC[] THEN
    USE_THEN "slo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "anz" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. e < m ==> (&p) divides (na:num->int) e`
  (LABEL_TAC "ndiv") THENL
   [EXPAND_TAC "na" THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&0 < lmb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`\e:num. &0:int`; `nb:num->int`; `{e:num | e < m}`]
      ISUM_LT_ALL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; ISUM_0; IN_ELIM_THM; NOT_IMP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REMOVE_THEN "sl" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
      MATCH_MP_TAC rl1 THEN
      MAP_EVERY EXISTS_TAC [`log((abv:A->real)(q (e:num)))`; `--lmb`] THEN
      ASM_REAL_ARITH_TAC;
      REMOVE_THEN "a2" MP_TAC THEN
      UNDISCH_TAC `&0 <= &p * n2:int` THEN
      SPEC_TAC(`isum {e:num | e < m} (nb:num->int)`,`sb:int`) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(lmb < &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`\e:num. &p:int`; `na:num->int`; `{e:num | e < m}`]
      ISUM_LE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; ISUM_CONST; CARD_NUMSEG_LT;
                 IN_ELIM_THM; NOT_IMP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REMOVE_THEN "sl" (MP_TAC o SPEC `e:num`) THEN
      REMOVE_THEN "ndiv" (MP_TAC o SPEC `e:num`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(LABEL_TAC "dle" o MATCH_MP INT_DIVIDES_LE) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (na:num->int) e` MP_TAC THENL
       [REWRITE_TAC[int_lt; int_of_num_th] THEN MATCH_MP_TAC rl1 THEN
        MAP_EVERY EXISTS_TAC [`log((abv:A->real)(q (e:num)))`; `lmb:real`]
        THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "dle" MP_TAC THEN
      MP_TAC(SPEC `p:num` INT_POS) THEN INT_ARITH_TAC;
      REMOVE_THEN "a1" MP_TAC THEN REWRITE_TAC[INT_NOT_LE] THEN
      SUBGOAL_THEN `&p * &t + &p <= &m * &p:int` MP_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
        REWRITE_TAC[ARITH_RULE `p * t + p = (t + 1) * p`] THEN
        REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
        UNDISCH_TAC `t < m` THEN ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `p:num` INT_POS) THEN
      SUBGOAL_THEN `~(&p:int = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
      UNDISCH_TAC `&0 <= &p * n1:int` THEN
      SPEC_TAC(`isum {e:num | e < m} (na:num->int)`,`sa:int`) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `lmb = &0` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!e. e IN {e:num | e < m} ==> (nb:num->int) e = &0`
  MP_TAC THENL
   [MATCH_MP_TAC ISUM_POS_EQ_0 THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REMOVE_THEN "sl" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ADD_LID] THEN STRIP_TAC THEN
      REWRITE_TAC[int_le; int_of_num_th] THEN MATCH_MP_TAC rl2 THEN
      EXISTS_TAC `log((abv:A->real)(q (e:num)))` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= isum {e:num | e < m} (nb:num->int)` MP_TAC THENL
       [MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "a2" MP_TAC THEN
      UNDISCH_TAC `&0 <= &p * n2:int` THEN
      SPEC_TAC(`isum {e:num | e < m} (nb:num->int)`,`sb:int`) THEN
      INT_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "nb0")] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> (!P. P IN (adom:num->(B->bool)->bool) e
                 ==> curve_ord l P (gq:B) = &0) /\
            (na:num->int) e = &0`
  (LABEL_TAC "az") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sl" (MP_TAC o SPEC `e:num`) THEN
    USE_THEN "nb0" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_ADD_LID;
                INT_ADD_RID] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n1:int = &t /\ n2:int = &0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `isum {e:num | e < m} (na:num->int) = &0 /\
      isum {e:num | e < m} (nb:num->int) = &0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ISUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "a1" MP_TAC THEN REMOVE_THEN "a2" MP_TAC THEN
    ASM_REWRITE_TAC[INT_NEG_0; INT_ENTIRE; INT_OF_NUM_EQ;
                    INT_ARITH `x - y:int = &0 <=> x = y`;
                    INT_EQ_MUL_LCANCEL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "n1" THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "plc" (MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
         (ee:(B->bool)frag)`] CURVE_DIVISOR_DEGREE_NONNEG_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(pm2:(B->bool)->(C->bool)) P`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `ee:(B->bool)frag`; `(pm2:(B->bool)->(C->bool)) P`]
     CURVE_CHART_REDUCTION_FIBRE_ZERO) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "az" (MP_TAC o SPEC `e:num`) THEN
    REMOVE_THEN "anz" (MP_TAC o SPECL [`e:num`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The reductions of a fibre divisor have the degrees t and 0.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_DIVISOR_REDUCTION_DEGREE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom1,pm1) d) = &t /\
         curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom2,pm2) d) = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat fd" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "fd" (fun f ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))
    THEN STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_COORDINATES_GENERAL_POSITION (CONJ c a))))) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `IMAGE (ys:num->C->bool) {j | j < t}`]
   CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "cov" (fun th -> MATCH_MP_TAC(el 12 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "dat" (MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[curve_cover_coordinates]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE TROPICAL LEMMA. Residue curve of genus 0 and of characteristic p, a   *)
(* coordinate datum. Let dw be a divisor of degree 0, da an admissible       *)
(* divisor whose class lies in K0, gw a function with divisor p dw - da,     *)
(* and c a scaling of gw on the first chart such that p divides the orders   *)
(* of the residue at all the nodes xs e. Then the class of dw lies in K0.    *)
(* (dw + base is linearly equivalent to an effective divisor ee, by a        *)
(* section x; gw x^p has the divisor p ee - (p base + da) and the scaling    *)
(* c cx^p, with node orders still divisible by p: the effective case puts    *)
(* ee on the first chart, so ee - base is admissible, and the class of       *)
(* p (ee - base) is that of da: K0 is p-saturated in the good classes.)      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TROPICAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p dw da gw c.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\
     dw IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
     curve_divisor_degree (k,l) h dw = &0 /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) da /\
     right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0}) da IN
     curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) /\
     gw IN ring_carrier l /\ ~(gw = ring_0 l) /\
     (!P. curve_place (k,l) h P
          ==> curve_ord l P gw = &p * dest_frag dw P - dest_frag da P) /\
     c IN ring_carrier k /\ ring_mul l (h c) gw IN w1 /\
     ~(r1(ring_mul l (h c) gw) = ring_0 fb) /\
     (!e. e < m
          ==> (&p) divides curve_ord fb (xs e) (r1(ring_mul l (h c) gw)))
     ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) dw IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and rp1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`]
  and il = prove
   (`!p a b:int. p divides a ==> p divides (a + p * b)`,
    INTEGER_TAC)
  and unabbrev nm =
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = nm)) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp pc dwc dwd ada dak gc gn gord sc sw sr sdiv" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    LABEL_TAC "dj" (MATCH_MP CURVE_COVER_CHART_DOMAINS_DISJOINT th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "tm"
   (CONJUNCT1(REWRITE_RULE[curve_cover_coordinates] th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "tm" (fun a ->
    LABEL_TAC "gl" (CONJUNCT1(MATCH_MP CURVE_COVER_GENUS_ZERO_GENUS
     (CONJ c (CONJ g a))))))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "f0"
   (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE
     (CONJ (ASSUME `valuation_subring k (v:A->bool)`) th))) THEN
  ABBREV_TAC
   `b0 = curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts)` THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "f0" (fun f ->
    (let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR
                  (CONJ c (CONJ a f))) in
     LABEL_TAC "b0c" (el 0 ths) THEN LABEL_TAC "b0n" (el 1 ths) THEN
     LABEL_TAC "b0g" (el 2 ths) THEN LABEL_TAC "b0d" (el 5 ths)) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_COVER_FIBRE_DIVISOR_REDUCTION_DEGREE
      (CONJ c (CONJ a f)))))) THEN
  USE_THEN "ada" (STRIP_ASSUME_TAC o REWRITE_RULE[curve_cover_admissible])
  THEN
  USE_THEN "cov" (fun c -> USE_THEN "ada" (fun a ->
    LABEL_TAC "dad" (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ c a)))) THEN
  SUBGOAL_THEN
   `(da:(B->bool)frag) IN
    group_carrier(free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  (LABEL_TAC "dac") THENL
   [USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_add dw (b0:(B->bool)frag)`]
   CURVE_RIEMANN_NONZERO_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID; INT_LE_REFL] THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "xn")))
  THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_ADD] THEN
  USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xl")) THEN
  MP_TAC(SPEC `x:B` (REWRITE_RULE[curve_has_principal_divisors]
    (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "dxc" (el 0 ths) THEN LABEL_TAC "dxo" (el 1 ths) THEN
    LABEL_TAC "dxd" (el 2 ths))) THEN
  ABBREV_TAC `ee = frag_add dx (frag_add dw (b0:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `(ee:(B->bool)frag) IN
    group_carrier(free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    (!P. curve_place (k,l) h P
         ==> dest_frag ee P =
             curve_ord l P x + (dest_frag dw P + dest_frag b0 P)) /\
    curve_divisor_degree (k,l) h ee = &t`
  (CONJUNCTS_THEN2 (LABEL_TAC "eec")
    (CONJUNCTS_THEN2 (LABEL_TAC "eev") (LABEL_TAC "eed"))) THENL
   [unabbrev "ee" THEN
    REWRITE_TAC[DEST_FRAG_ADD; CURVE_DIVISOR_DEGREE_ADD] THEN
    ASM_SIMP_TAC[INT_ADD_LID] THEN
    REPEAT(MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_ADD THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P ==> &0 <= dest_frag (ee:(B->bool)frag) P`
  (LABEL_TAC "een") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (rp1 @ [`x:B`]) REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cx:A` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "cxc" (el 0 ths) THEN LABEL_TAC "cxw" (el 2 ths) THEN
    LABEL_TAC "cxr" (el 3 ths))) THEN
  ABBREV_TAC `gq = ring_mul l (gw:B) (ring_pow l x p)` THEN
  ABBREV_TAC `cq = ring_mul k (c:A) (ring_pow k cx p)` THEN
  MP_TAC(ISPECL (rp1 @ [`x:B`; `cx:A`; `p:num`])
    REGULAR_PROLONGATION_SCALING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "pw" (CONJUNCT1 th) THEN
    LABEL_TAC "pr" (CONJUNCT2(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `ring_pow l (x:B) p IN ring_carrier l /\
    ~(ring_pow l (x:B) p = ring_0 l) /\
    ring_pow k (cx:A) p IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   (rp1 @ [`gw:B`; `ring_pow l (x:B) p`; `c:A`; `ring_pow k (cx:A) p`])
   REGULAR_PROLONGATION_SCALING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "qw" (CONJUNCT1 th) THEN
    LABEL_TAC "qr" (CONJUNCT2(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `(gq:B) IN ring_carrier l /\ ~(gq = ring_0 l) /\
    (cq:A) IN ring_carrier k`
  (CONJUNCTS_THEN2 (LABEL_TAC "qc")
    (CONJUNCTS_THEN2 (LABEL_TAC "qn") (LABEL_TAC "qk"))) THENL
   [MAP_EVERY unabbrev ["gq"; "cq"] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> (&p) divides
            curve_ord fb ((xs:num->C->bool) e)
                         ((r1:B->C)(ring_mul l (h(cq:A)) gq))`
  (LABEL_TAC "qdiv") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e)`
    ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     (rp1 @ [`subfield_generated fb (IMAGE (s:A->C) v)`; `I:C->C`;
             `(xs:num->C->bool) e`; `gw:B`; `ring_pow l (x:B) p`; `c:A`;
             `ring_pow k (cx:A) p`])
     REGULAR_PROLONGATION_SCALING_MUL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     (rp1 @ [`subfield_generated fb (IMAGE (s:A->C) v)`; `I:C->C`;
             `(xs:num->C->bool) e`; `x:B`; `cx:A`; `p:num`])
     REGULAR_PROLONGATION_SCALING_POW_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC il THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (gq:B) =
            &p * dest_frag ee P -
            dest_frag (frag_add (frag_cmul (&p) b0) da) P`
  (LABEL_TAC "qo") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN unabbrev "gq" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gw:B`;
                   `ring_pow l (x:B) p`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                   `p:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `dn = frag_add (frag_cmul (&p) b0) (da:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor (dom1:(B->bool)->bool,dom2)
      (dn:(B->bool)frag) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_chart_reduction (dom1,pm1:(B->bool)->(C->bool)) dn) =
    &p * &t /\
    curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
      (curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool)) dn) = &0`
  STRIP_ASSUME_TAC THENL
   [unabbrev "dn" THEN
    REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; CURVE_CHART_REDUCTION_CMUL;
                CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_CMUL] THEN
    ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_ADD; CURVE_COVER_GOOD_DIVISOR_CMUL;
                 INT_ADD_RID; INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `t < m` ASSUME_TAC THENL
   [USE_THEN "tm" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   (cv @ [`t:num`; `p:num`; `ee:(B->bool)frag`; `dn:(B->bool)frag`;
          `gq:B`; `cq:A`]) CURVE_COVER_TROPICAL_EFFECTIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "off") (LABEL_TAC "r1e")) THEN
  SUBGOAL_THEN
   `!P. P IN frag_support (ee:(B->bool)frag) ==> P IN dom1`
  (LABEL_TAC "sup") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
      EXISTS_TAC `ee:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(P:B->bool) IN frag_support (ee:(B->bool)frag)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    REMOVE_THEN "off" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s)
      (dom1:(B->bool)->bool,pm1) (dom2,pm2)
      (frag_sub ee (b0:(B->bool)frag))`
  (LABEL_TAC "adD") THENL
   [SUBGOAL_THEN
     `curve_cover_good_divisor (dom1:(B->bool)->bool,dom2)
        (ee:(B->bool)frag) /\
      curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
        (ee:(B->bool)frag) = frag_0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[curve_cover_good_divisor; SUBSET; IN_UNION] THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC CURVE_CHART_REDUCTION_OFF_DOM THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_SUB;
                CURVE_DIVISOR_DEGREE_SUB] THEN
    ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_SUB; CURVE_DIVISOR_DEGREE_0;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0})
      (frag_cmul (&p) (frag_sub ee (b0:(B->bool)frag))) IN
    curve_cover_k0 (k,l) h (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "pk") THENL
   [SUBGOAL_THEN
     `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        (curve_principal_divisors (k,l) h INTER
         {c | curve_divisor_degree (k,l) h c = &0})
        (frag_cmul (&p) (frag_sub ee (b0:(B->bool)frag))) =
      right_coset (free_abelian_group {w | curve_place (k,l) h w})
        (curve_principal_divisors (k,l) h INTER
         {c | curve_divisor_degree (k,l) h c = &0}) da`
    SUBST1_TAC THENL [ALL_TAC; USE_THEN "dak" ACCEPT_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `frag_cmul (&p) (frag_sub ee (b0:(B->bool)frag))`;
      `da:(B->bool)frag`] CURVE_PIC0_COSET_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_SUB;
                      INT_SUB_REFL; INT_MUL_RZERO] THEN
      MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_CMUL THEN
      MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_CMUL THEN
      MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `gq:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "qo" (MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN unabbrev "dn" THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `frag_sub ee (b0:(B->bool)frag)`])
   CURVE_COVER_K0_ROOT_GOOD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {e | curve_divisor_degree (k,l) h e = &0}) dw =
    right_coset (free_abelian_group {w | curve_place (k,l) h w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0})
      (frag_sub ee (b0:(B->bool)frag))`
  SUBST1_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw:(B->bool)frag`;
    `frag_sub ee (b0:(B->bool)frag)`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL] THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_inv l (x:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* 5. SEMILINEAR PAIRS OF THE DATUM.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let (sg,tg) be a semilinear pair that fixes the coordinates ts j and      *)
(* maps the fibres of the datum into themselves, and that keeps the          *)
(* integers of the first chart and their residues. For a class w with p w    *)
(* in K0: p (s w) lies in K0 and s w - w lies in K0. (If gw has the divisor  *)
(* p dw - da and the scaling c, then sg gw has the divisor p (s dw) - s da   *)
(* and the scaling tg c with the SAME residue; so sg gw / gw has the         *)
(* residue 1 for the scaling tg c / c, and the tropical lemma applies to     *)
(* s dw - dw and s da - da.)                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_AUTOMORPHISM_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p sg tg w.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\ curve_cover_coordinate_automorphism (k,l)
         h (dom1,pm1) (t,ys,ts) (sg,tg) /\
     (!f. f IN w1 ==> sg f IN w1 /\ r1 (sg f) = r1 f) /\
     w IN group_carrier (curve_pic0 (k,l) h) /\ group_pow (curve_pic0 (k,l)
         h) (w) p IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))
     ==> group_pow (curve_pic0 (k,l) h) (IMAGE (frag_extend (frag_of o IMAGE
         (sg))) (w)) p IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
         (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
         group_div (curve_pic0 (k,l) h) (IMAGE (frag_extend (frag_of o IMAGE
             (sg))) (w)) w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2)
        (curve_cover_nodes m (xs,xt))`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and rp1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`]
  and gal = [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`]
  and unabbrev nm =
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = nm)) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat pp pc aut cl wc zk" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "aut" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_coordinate_automorphism] th)
    in LABEL_TAC "sga" (el 0 ths) THEN LABEL_TAC "tga" (el 1 ths) THEN
       LABEL_TAC "sl" (el 2 ths)) THEN
  USE_THEN "sga" (X_CHOOSE_TAC `sg':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\
    (!a. a IN ring_carrier k ==> (tg:A->A) a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  REMOVE_THEN "wc" MP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dw:(B->bool)frag`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "dwc") (LABEL_TAC "dwd"))
     SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (sg:B->B)) (dw:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_extend (frag_of o IMAGE sg) dw) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tg:A->A` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL (gal @ [`dw:(B->bool)frag`])
        CURVE_DIVISOR_DEGREE_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (gal @ [`dw:(B->bool)frag`]) CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_extend (frag_of o IMAGE (sg:B->B)) (dw:(B->bool)frag)`; `p:num`]
   CURVE_PIC0_POW_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_extend (frag_of o IMAGE (sg:B->B)) (dw:(B->bool)frag)`;
    `dw:(B->bool)frag`] CURVE_PIC0_DIV_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "zk" MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw:(B->bool)frag`; `p:num`]
   CURVE_PIC0_POW_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "zk") THEN
  SUBGOAL_THEN
   `frag_cmul (&p) (dw:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_cmul (&p) dw) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_CMUL; CURVE_DIVISOR_DEGREE_CMUL;
                 INT_MUL_RZERO];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "aut" (fun u -> USE_THEN "zk" (fun z -> MP_TAC(CONJUNCT1
     (MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
       (CONJ c (CONJ g (CONJ a (CONJ u z))))))))))) THEN
  MP_TAC(ISPECL (gal @ [`frag_cmul (&p) (dw:(B->bool)frag)`])
    CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "k1") THEN
  CONJ_TAC THENL [USE_THEN "k1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "zk" (fun z ->
      let th = MATCH_MP CURVE_COVER_K0_DIVISOR (CONJ c (CONJ g (CONJ a z)))
      in LABEL_TAC "fz" (CONJUNCT1 th) THEN MP_TAC(CONJUNCT2 th))))) THEN
  ABBREV_TAC
   `ez = curve_cover_k0_divisor (k,l) (h:A->B) (dom1,pm1)
          (t,ys:num->C->bool,ts)
          (right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {e | curve_divisor_degree (k,l) h e = &0})
            (frag_cmul (&p) dw))` THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fz" (fun f ->
      (let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR_K0
                   (CONJ c (CONJ a f))) in
       LABEL_TAC "ada" (el 0 ths) THEN LABEL_TAC "dak" (el 2 ths))) THEN
    USE_THEN "aut" (fun u ->
      (let th = MATCH_MP CURVE_COVER_COORDINATE_AUTOMORPHISM_DIVISOR
                 (CONJ c (CONJ a u)) in
       LABEL_TAC "sb0" (CONJUNCT1 th) THEN
       LABEL_TAC "sfib" (CONJUNCT2 th))))) THEN
  USE_THEN "sfib" (fun th -> USE_THEN "fz" (fun f ->
    LABEL_TAC "sfz" (MATCH_MP th f))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "sfz" (fun f ->
      (let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR_K0
                   (CONJ c (CONJ a f))) in
       LABEL_TAC "sada" (el 0 ths) THEN LABEL_TAC "sdak" (el 2 ths))))) THEN
  ABBREV_TAC
   `b0 = curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts)` THEN
  ABBREV_TAC
   `sdw = frag_extend (frag_of o IMAGE (sg:B->B)) (dw:(B->bool)frag)` THEN
  ABBREV_TAC
   `sez = frag_extend (frag_of o IMAGE (sg:B->B)) (ez:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `frag_sub ez (b0:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_sub ez b0) = &0 /\
    frag_sub sez (b0:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_sub sez b0) = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "gdiv" MATCH_MP_TAC THEN USE_THEN "ada"
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[curve_cover_admissible]);
      USE_THEN "cov" (fun c -> USE_THEN "ada" (fun a -> ACCEPT_TAC
       (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ c a))));
      USE_THEN "gdiv" MATCH_MP_TAC THEN USE_THEN "sada"
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[curve_cover_admissible]);
      USE_THEN "cov" (fun c -> USE_THEN "sada" (fun a -> ACCEPT_TAC
       (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ c a))))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&p) (dw:(B->bool)frag)`;
    `frag_sub ez (b0:(B->bool)frag)`] CURVE_PIC0_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(X_CHOOSE_THEN `gw:B` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "gc" (el 0 ths) THEN LABEL_TAC "gn" (el 1 ths) THEN
    LABEL_TAC "go" (el 2 ths)) o CONJUNCT2) THEN
  MP_TAC(ISPECL
   (gal @ [`frag_sub (frag_cmul (&p) dw) (frag_sub ez (b0:(B->bool)frag))`;
           `gw:B`]) CURVE_DIVISOR_IMAGE_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_CMUL] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
  DISCH_THEN(LABEL_TAC "sgo") THEN
  USE_THEN "go" (LABEL_TAC "go2" o
    REWRITE_RULE[DEST_FRAG_SUB; DEST_FRAG_CMUL]) THEN
  SUBGOAL_THEN
   `(sg:B->B) gw IN ring_carrier l /\ ring_inv l (gw:B) IN ring_carrier l /\
    ~(ring_inv l (gw:B) = ring_0 l) /\ ~((sg:B->B) gw = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(gw:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(sg':B->B)((sg:B->B) gw)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `gv = ring_mul l ((sg:B->B) gw) (ring_inv l gw)` THEN
  SUBGOAL_THEN `(gv:B) IN ring_carrier l /\ ~(gv = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [unabbrev "gv" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (gv:B) =
            &p * dest_frag (frag_sub sdw (dw:(B->bool)frag)) P -
            dest_frag (frag_sub (frag_sub sez b0)
                                (frag_sub ez (b0:(B->bool)frag))) P`
  (LABEL_TAC "vo") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN unabbrev "gv" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `(sg:B->B) gw`; `ring_inv l (gw:B)`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gw:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "sgo" (MP_TAC o SPEC `P:B->bool`) THEN
    REMOVE_THEN "go2" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL (rp1 @ [`gw:B`]) REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "cc" (el 0 ths) THEN LABEL_TAC "cw" (el 2 ths) THEN
    LABEL_TAC "cr" (el 3 ths))) THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ (tg:A->A) c IN ring_carrier k /\
    ring_inv k (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REMOVE_THEN "cl" (MP_TAC o SPEC `ring_mul l ((h:A->B) c) gw`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(sg:B->B)(ring_mul l (h(c:A)) gw) = ring_mul l (h((tg:A->A) c)) (sg gw)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:A->B) c`; `gw:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw") (LABEL_TAC "tr")) THEN
  MP_TAC(ISPECL (rp1 @ [`gw:B`; `c:A`]) REGULAR_PROLONGATION_SCALING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "iw" (el 0 ths) THEN LABEL_TAC "ir" (el 1 ths) THEN
    LABEL_TAC "inz" (el 2 ths)) THEN
  ABBREV_TAC `cu = ring_mul k ((tg:A->A) c) (ring_inv k c)` THEN
  MP_TAC(ISPECL
   (rp1 @ [`(sg:B->B) gw`; `ring_inv l (gw:B)`; `(tg:A->A) c`;
           `ring_inv k (c:A)`]) REGULAR_PROLONGATION_SCALING_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "vw" (el 0 ths) THEN LABEL_TAC "vr" (el 1 ths) THEN
    LABEL_TAC "vn" (el 2 ths)) THEN
  SUBGOAL_THEN `(cu:A) IN ring_carrier k` ASSUME_TAC THENL
   [unabbrev "cu" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> (&p) divides
            curve_ord fb ((xs:num->C->bool) e)
                         ((r1:B->C)(ring_mul l (h(cu:A)) gv))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r1:B->C)(ring_mul l (h(cu:A)) gv) = ring_1 fb`
    SUBST1_TAC THENL
     [USE_THEN "vr" SUBST1_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REGULAR_PROLONGATION_HOM_FACTS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`] CURVE_ORD_1) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[COMPONENT_CHART_IMP]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_RULE `!d:int. d divides &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub sdw (dw:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_sub sdw dw) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_SUB; CURVE_DIVISOR_DEGREE_SUB;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s)
      (dom1:(B->bool)->bool,pm1) (dom2,pm2)
      (frag_sub (frag_sub sez b0) (frag_sub ez (b0:(B->bool)frag)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_SUB THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0})
      (frag_sub (frag_sub sez b0) (frag_sub ez (b0:(B->bool)frag))) IN
    curve_cover_k0 (k,l) h (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `frag_sub sez (b0:(B->bool)frag)`;
      `frag_sub ez (b0:(B->bool)frag)`] CURVE_PIC0_DIV_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (cv @ [`t:num`; `ys:num->C->bool`; `ts:num->B`; `p:num`;
          `frag_sub sdw (dw:(B->bool)frag)`;
          `frag_sub (frag_sub sez b0) (frag_sub ez (b0:(B->bool)frag))`;
          `gv:B`; `cu:A`]) CURVE_COVER_TROPICAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_cover_trop_saved_interface;;
type_invention_error := mg_cover_trop_saved_tie;;
