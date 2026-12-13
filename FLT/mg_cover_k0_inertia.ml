(* ========================================================================= *)
(* THE KERNEL K0 OF THE SPECIALIZATION AT GENUS 0: AUTOMORPHISMS THAT ACT ON *)
(* ITS p-TORSION BY A SCALAR.                                                *)
(*                                                                           *)
(* Setting (FLT/mg_cover_k0_levels.ml): a covering with two components       *)
(* whose residue curve has genus 0, with a coordinate datum (t,ys,ts); every *)
(* x in K0 has coordinates d_j(x), j < t, in the base field k. Let p be an   *)
(* odd prime with 0 < abv p < 1 and lam in k with abv lam^(p-1) = abv p and  *)
(* the residue of p / lam^(p-1) equal to -1 (lam = z - 1 for a p-th root of  *)
(* unity z other than 1). The elements of K0 with p-th power 1 have their    *)
(* coordinates in lam v and are separated by them modulo lam.                *)
(*                                                                           *)
(* The theorems:                                                             *)
(*  CURVE_COVER_K0_TORSION_COORDINATE_MUL, _COORDINATE_POW                   *)
(*     on the elements with p-th power 1 the coordinates are additive        *)
(*     modulo lam^2: abv (d_j(u u') - (d_j(u) + d_j(u'))) <= abv lam^2 and   *)
(*     abv (d_j(u^c) - c d_j(u)) <= abv lam^2;                               *)
(*  CURVE_COVER_K0_TORSION_SCALAR                                            *)
(*     a coordinate automorphism (sg,tg) such that tg is the identity modulo *)
(*     the maximal ideal of v (abv (tg x - x) < 1 on v) and tg lam = c lam   *)
(*     modulo lam times that ideal (abv (tg lam - c lam) < abv lam) maps     *)
(*     every u in K0 with p-th power 1 to u^c: the coordinates of the image  *)
(*     are tg (d_j(u)), and they differ from those of u^c by less than       *)
(*     abv lam. (The case c = 1 with tg lam = lam is                         *)
(*     CURVE_COVER_K0_TORSION_FIXED.)                                        *)
(*  CURVE_COVER_K0_TORSION_SCALAR_ROOT                                       *)
(*     the same for lam = z - 1 and tg z = z^c.                              *)
(* The strict ultrametric                                                    *)
(* inequality in the forms NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LT, _SUB_LT;    *)
(* NONARCHIMEDEAN_ABSOLUTE_VALUE_POW_SUB_1_LINEAR: abv (z^c - 1 - c (z - 1)) *)
(* <= abv (z - 1)^2 when abv (z - 1) <= 1; and                               *)
(* NONARCHIMEDEAN_ABSOLUTE_VALUE_SEMILINEAR_SCALAR: an endomorphism tg that  *)
(* is the identity modulo the maximal ideal and has tg lam = c lam modulo    *)
(* lam times that ideal has abv (tg a - c a) < abv lam for every a in lam v. *)
(*                                                                           *)
(* The needs line is read as in a fresh load of that file. The text is       *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_k0_inertia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_k0_levels.ml";;
type_invention_error := true;;

let mg_cover_k0_inertia_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The assumptions with the given labels, in that order, for a theorem       *)
(* tactic on the list.                                                       *)

let K0I_USE_TAC labs (ttac:thm list->tactic) : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) labs) (asl,w);;

(* ========================================================================= *)
(* Nonarchimedean absolute values.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The strict ultrametric inequality.                                        *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LT = prove
 (`!k (f:A->real) x y b.
        nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x < b /\ f y < b
        ==> f(ring_add k x y) < b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `max ((f:A->real) x) (f y)` THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE; REAL_MAX_LT]);;

let NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LT = prove
 (`!k (f:A->real) x y b.
        nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x < b /\ f y < b
        ==> f(ring_sub k x y) < b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `max ((f:A->real) x) (f y)` THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE; REAL_MAX_LT]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an element near 1: z^c = 1 + c (z - 1) modulo (z - 1)^2.        *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_POW_SUB_1_LINEAR = prove
 (`!k (f:A->real) z c.
        nonarchimedean_absolute_value k f /\ z IN ring_carrier k /\
        f(ring_sub k z (ring_1 k)) <= &1
        ==> f(ring_sub k (ring_sub k (ring_pow k z c) (ring_1 k))
                (ring_mul k (ring_of_num k c) (ring_sub k z (ring_1 k)))) <=
            f(ring_sub k z (ring_1 k)) pow 2`,
  let lemma = prove
   (`!(k:A ring) z w n.
        z IN ring_carrier k /\ w IN ring_carrier k /\ n IN ring_carrier k
        ==> ring_sub k (ring_sub k (ring_mul k z w) (ring_1 k))
              (ring_mul k (ring_add k n (ring_1 k))
                 (ring_sub k z (ring_1 k))) =
            ring_add k
             (ring_mul k z
               (ring_sub k (ring_sub k w (ring_1 k))
                  (ring_mul k n (ring_sub k z (ring_1 k)))))
             (ring_mul k n
               (ring_mul k (ring_sub k z (ring_1 k))
                  (ring_sub k z (ring_1 k))))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and zeq = prove
   (`!(k:A ring) z.
        z IN ring_carrier k
        ==> z = ring_add k (ring_sub k z (ring_1 k)) (ring_1 k)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  INTRO_TAC "na zk l1" THEN
  USE_THEN "na" (LABEL_TAC "av" o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k):A IN ring_carrier k`
  (LABEL_TAC "lk") THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_1 k) <= &1` (LABEL_TAC "f1") THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `1`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) z <= &1` (LABEL_TAC "z1") THENL
   [USE_THEN "zk" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MATCH_MP zeq th]) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN
    USE_THEN "lk" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_LZERO th]) THEN
    SIMP_TAC[RING_SUB_REFL; RING_1; RING_0] THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  REWRITE_TAC[ring_pow; ring_of_num] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_pow k (z:A) c`;
                 `ring_of_num k c:A`] lemma) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  ANTS_TAC THENL [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_sub k (ring_pow k z c) (ring_1 k))
      (ring_mul k (ring_of_num k c) (ring_sub k z (ring_1 k))):A
    IN ring_carrier k`
  (LABEL_TAC "ek") THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; ABSOLUTE_VALUE_MUL] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_SQUARE] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism tg that is the identity modulo the maximal ideal of the   *)
(* unit ball v, with tg lam = c lam modulo lam times that ideal: then        *)
(* tg a = c a modulo lam times the ideal for every a = b lam, b in v.        *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_SEMILINEAR_SCALAR = prove
 (`!k (f:A->real) v tg lam c b.
        nonarchimedean_absolute_value k f /\
        (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1)) /\
        ring_homomorphism (k,k) tg /\
        (!x. x IN v ==> f(ring_sub k (tg x) x) < &1) /\
        lam IN ring_carrier k /\
        f(ring_sub k (tg lam) (ring_mul k (ring_of_num k c) lam)) < f lam /\
        b IN ring_carrier k /\ b IN v
        ==> f(ring_sub k (tg(ring_mul k b lam))
                         (ring_mul k (ring_of_num k c) (ring_mul k b lam))) <
            f lam`,
  let ident = prove
   (`!(k:A ring) tb tl b lam n.
        tb IN ring_carrier k /\ tl IN ring_carrier k /\
        b IN ring_carrier k /\ lam IN ring_carrier k /\ n IN ring_carrier k
        ==> ring_sub k (ring_mul k tb tl) (ring_mul k n (ring_mul k b lam)) =
            ring_add k (ring_mul k (ring_sub k tb b) tl)
                       (ring_mul k b (ring_sub k tl (ring_mul k n lam)))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and tleq = prove
   (`!(k:A ring) tl x.
        tl IN ring_carrier k /\ x IN ring_carrier k
        ==> tl = ring_add k (ring_sub k tl x) x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and r1 = prove
   (`!x y L. &0 <= x /\ x < &1 /\ &0 <= y /\ y <= L /\ &0 < L
             ==> x * y < L`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LET_TRANS `x * L:real` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LT_RMUL])
  and r2 = prove
   (`!x y L. &0 <= x /\ x <= &1 /\ &0 <= y /\ y < L ==> x * y < L`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LET_TRANS `&1 * y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_LID]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "na ub th ti lk tl bk bv" THEN
  USE_THEN "na" (LABEL_TAC "av" o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> tg x IN ring_carrier k`
  (LABEL_TAC "tc") THENL
   [USE_THEN "th" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tg:A->A) b IN ring_carrier k /\ tg lam IN ring_carrier k /\
    ring_of_num k c:A IN ring_carrier k /\
    ring_mul k (ring_of_num k c) lam:A IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((tg:A->A) b) b IN ring_carrier k /\
    ring_sub k (tg lam) (ring_mul k (ring_of_num k c) lam) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (f:A->real) lam` (LABEL_TAC "l0") THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC
     `(f:A->real)
      (ring_sub k (tg lam) (ring_mul k (ring_of_num k c) lam))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_of_num k c) <= &1` (LABEL_TAC "n1") THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) ((tg:A->A) lam) <= f lam` (LABEL_TAC "tl1") THENL
   [MP_TAC(ISPECL [`k:A ring`; `(tg:A->A) lam`;
                   `ring_mul k (ring_of_num k c) lam:A`] tleq) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  USE_THEN "th" (fun th -> USE_THEN "bk" (fun bk -> USE_THEN "lk" (fun lk ->
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL th)
                  (CONJ bk lk)]))) THEN
  MP_TAC(ISPECL [`k:A ring`; `(tg:A->A) b`; `(tg:A->A) lam`; `b:A`; `lam:A`;
                 `ring_of_num k c:A`] ident) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LT THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC r1 THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  USE_THEN "ub" (fun ub -> USE_THEN "bk" (fun bk ->
    REWRITE_TAC[GSYM(MATCH_MP ub bk)])) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 1. THE COORDINATES ON THE p-TORSION OF K0 ARE ADDITIVE MODULO lam^2.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For u, u' in K0 with p-th power 1 and all j:                              *)
(*    abv (d_j(u u') - (d_j(u) + d_j(u'))) <= abv lam^2                      *)
(* (CURVE_COVER_K0_COORDINATE_ADD; the radii are at most abv lam).           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_COORDINATE_MUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam u u'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h) /\
     u' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u' p = group_id (curve_pic0 (k,l) h)
     ==> !j. j < t
             ==> abv (ring_sub k
                       (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                          (t,ys,ts) (group_mul (curve_pic0 (k,l) h) u u') j)
                       (ring_add k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) u j)
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) u' j))) <=
                 abv lam pow 2`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up vk vp" THEN
  K0I_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2n"; "pp0"; "pp1"; "lamk"; "lamp"; "base";
    "uk"; "up"; "vk"; "vp"]
   (function
      [c; g; a; pp; p2; p0; p1; lk; lp; bs; uk; up; vk; vp] ->
        let hyp z = CONJ c (CONJ g (CONJ a z)) in
        let lev z = hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk
                      (CONJ lp (CONJ bs z))))))) in
        LABEL_TAC "add"
         (MATCH_MP CURVE_COVER_K0_COORDINATE_ADD (hyp (CONJ uk vk))) THEN
        LABEL_TAC "ru"
         (MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE (lev (CONJ uk up))) THEN
        LABEL_TAC "rv"
         (MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE (lev (CONJ vk vp))) THEN
        LABEL_TAC "ru0" (el 2 (CONJUNCTS
         (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp uk)))) THEN
        LABEL_TAC "rv0" (el 2 (CONJUNCTS
         (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp vk))))
    | _ -> NO_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "add" (fun add ->
    MP_TAC(MATCH_MP add jl))) THEN
  MATCH_MP_TAC(REAL_ARITH `(r:real) <= b ==> x <= r ==> x <= b`) THEN
  REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  USE_THEN "ru" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ru0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rv0" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* For u in K0 with p-th power 1, all c and all j:                           *)
(*    abv (d_j(u^c) - c d_j(u)) <= abv lam^2.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_COORDINATE_POW = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
     ==> !c j. j < t
               ==> abv (ring_sub k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) (group_pow (curve_pic0 (k,l) h) u c) j)
                         (ring_mul k (ring_of_num k c)
                           (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) u j))) <=
                   abv lam pow 2`,
  let ident = prove
   (`!(r:A ring) x a b n.
        x IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        n IN ring_carrier r
        ==> ring_sub r x (ring_mul r (ring_add r n (ring_1 r)) a) =
            ring_add r (ring_sub r x (ring_add r a b))
                       (ring_sub r b (ring_mul r n a))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)) THEN
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))))) THEN
  K0I_USE_TAC ["cov"; "g0"; "dat"; "uk"] (function
      [c; g; a; uk] ->
        let fc = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS
                   (CONJ c (CONJ g (CONJ a uk)))) in
        LABEL_TAC "na" (el 0 fc) THEN LABEL_TAC "ku" (el 1 fc)
    | _ -> NO_TAC) THEN
  USE_THEN "sub" (fun sb -> USE_THEN "uk" (fun uk ->
    LABEL_TAC "uc" (MATCH_MP (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBGROUP_OF_IMP_SUBSET sb)) uk))) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    REWRITE_TAC[group_pow; ring_of_num] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "cid" (fun cid ->
     USE_THEN "ku" (fun ku ->
      REWRITE_TAC[MATCH_MP cid jl;
                  MATCH_MP RING_MUL_LZERO (MATCH_MP ku jl)]))) THEN
    SIMP_TAC[RING_SUB_REFL; RING_0] THEN
    USE_THEN "av" (fun av ->
      REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av; REAL_LE_POW_2]);
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) u c IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) /\
    group_pow (curve_pic0 (k,l) h) (group_pow (curve_pic0 (k,l) h) u c) p =
    group_id (curve_pic0 (k,l) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wk") (LABEL_TAC "wp")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
    ALL_TAC] THEN
  K0I_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2n"; "pp0"; "pp1"; "lamk"; "lamp"; "base";
    "uk"; "up"; "wk"; "wp"; "sub"]
   (function
      [c; g; a; pp; p2; p0; p1; lk; lp; bs; uk; up; wk; wp; sb] ->
        let hyp z = CONJ c (CONJ g (CONJ a z)) in
        let lev z = hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk
                      (CONJ lp (CONJ bs z))))))) in
        let mk = MATCH_MP IN_SUBGROUP_MUL (CONJ sb (CONJ uk wk)) in
        LABEL_TAC "mul" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATE_MUL
          (lev (CONJ uk (CONJ up (CONJ wk wp))))) THEN
        LABEL_TAC "kw" (el 1 (CONJUNCTS
         (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp wk)))) THEN
        LABEL_TAC "kuw" (el 1 (CONJUNCTS
         (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk))))
    | _ -> NO_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  REWRITE_TAC[group_pow; ring_of_num] THEN
  K0I_USE_TAC ["jl"; "mul"; "ih"; "ku"; "kw"; "kuw"; "na"] (function
      [jl; mul; ih; ku; kw; kuw; na] ->
        let aj = MATCH_MP ku jl and bj = MATCH_MP kw jl
        and xj = MATCH_MP kuw jl
        and nk = ISPECL [`k:A ring`; `c:num`] RING_OF_NUM in
        REWRITE_TAC[MATCH_MP ident (CONJ xj (CONJ aj (CONJ bj nk)))] THEN
        MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
        REWRITE_TAC[na; MATCH_MP mul jl; MATCH_MP ih jl] THEN
        CONJ_TAC THEN MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[xj; bj] THENL
         [MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[aj; bj];
          MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[aj; nk]]
    | _ -> NO_TAC));;

(* ========================================================================= *)
(* 2. AUTOMORPHISMS THAT ACT ON THE p-TORSION OF K0 BY A SCALAR.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A coordinate automorphism (sg,tg) with tg the identity modulo the maximal *)
(* ideal of v and tg lam = c lam modulo lam times that ideal maps every u in *)
(* K0 with p-th power 1 to u^c: the coordinates of the image are tg (d_j u), *)
(* those of u^c are c d_j(u) modulo lam^2, and d_j(u) lies in lam v; so the  *)
(* two classes have coordinates that differ by less than abv lam             *)
(* (CURVE_COVER_K0_TORSION_SEPARATED).                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_SCALAR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam sg tg c u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     (!x. x IN v ==> abv (ring_sub k (tg x) x) < &1) /\
     abv (ring_sub k (tg lam) (ring_mul k (ring_of_num k c) lam)) <
     abv lam /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u =
         group_pow (curve_pic0 (k,l) h) u c`,
  let divmul = prove
   (`!(k:A ring) a lam.
        field k /\ a IN ring_carrier k /\ lam IN ring_carrier k /\
        ~(lam = ring_0 k)
        ==> ring_mul k (ring_div k a lam) lam = a`,
    FIELD_TAC)
  and ident2 = prove
   (`!(r:A ring) x y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r x y = ring_sub r (ring_sub r x z) (ring_sub r y z)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and homc = prove
   (`!(k:A ring) tg x.
        ring_homomorphism (k,k) tg /\ x IN ring_carrier k
        ==> tg x IN ring_carrier k`,
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[])
  and r3 = prove
   (`!x y. &0 < x /\ x < &1 /\ y <= x pow 2 ==> y < x`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LET_TRANS `x pow 2` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base aut ti tl uk up" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th) THEN
    LABEL_TAC "vk" (el 13 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "av" (el 2 ths) THEN
    LABEL_TAC "ub" (el 3 ths) THEN LABEL_TAC "fk" (el 10 ths))) THEN
  USE_THEN "sub" (fun sb -> USE_THEN "uk" (fun uk ->
    LABEL_TAC "uc" (MATCH_MP (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBGROUP_OF_IMP_SUBSET sb)) uk))) THEN
  USE_THEN "aut" (fun aut -> USE_THEN "fe" (fun fe ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I
               [curve_cover_coordinate_automorphism] aut) in
    LABEL_TAC "hom" (MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM
      (CONJ fe (CONJ (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
    LABEL_TAC "th" (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
      (GEN_REWRITE_RULE I [ring_automorphism] (el 1 ths))))) THEN
  K0I_USE_TAC ["cov"; "g0"; "dat"; "aut"; "uk"] (function
      [c; g; a; aut; uk] ->
        let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
                   (CONJ c (CONJ g (CONJ a (CONJ aut uk))))) in
        LABEL_TAC "sk" (el 0 ths) THEN LABEL_TAC "sco" (el 2 ths)
    | _ -> NO_TAC) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B))
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) u) p =
    group_id (curve_pic0 (k,l) h)`
   (LABEL_TAC "sp") THENL
   [USE_THEN "hom" (fun hom -> USE_THEN "uc" (fun uc ->
    USE_THEN "up" (fun up ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hom) uc); up;
        el 1 (CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] hom))])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) u c IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) /\
    group_pow (curve_pic0 (k,l) h) (group_pow (curve_pic0 (k,l) h) u c) p =
    group_id (curve_pic0 (k,l) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wk") (LABEL_TAC "wp")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
    ALL_TAC] THEN
  K0I_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2n"; "pp0"; "pp1"; "lamk"; "lamp"; "base";
    "uk"; "up"; "sk"; "sp"; "wk"; "wp"; "av"]
   (function
      [c; g; a; pp; p2; p0; p1; lk; lp; bs; uk; up; sk; sp; wk; wp; av] ->
        let hyp z = CONJ c (CONJ g (CONJ a z)) in
        let lev z = hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk
                      (CONJ lp (CONJ bs z))))))) in
        let ct =
         `!j. j < t
              ==> (abv:A->real) (ring_sub k
                    (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                       (t,(ys:num->C->bool),ts)
                       (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) u) j)
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                       (t,ys,ts) (group_pow (curve_pic0 (k,l) h) u c) j)) <
                  abv lam` in
        LABEL_TAC "cu" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATES
          (lev (CONJ uk up))) THEN
        LABEL_TAC "pw" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATE_POW
          (lev (CONJ uk up))) THEN
        LABEL_TAC "kw" (el 1 (CONJUNCTS
          (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp wk)))) THEN
        LABEL_TAC "na" (el 0 (CONJUNCTS
          (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp uk)))) THEN
        LABEL_TAC "lb" (MATCH_MP ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS
          (CONJ av (CONJ pp (CONJ p0 (CONJ p1 (CONJ lk lp)))))) THEN
        MATCH_MP_TAC(DISCH ct (MATCH_MP CURVE_COVER_K0_TORSION_SEPARATED
          (lev (CONJ sk (CONJ sp (CONJ wk (CONJ wp (ASSUME ct))))))))
    | _ -> NO_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  K0I_USE_TAC
   ["jl"; "sco"; "cu"; "pw"; "kw"; "na"; "lb"; "vk"; "fk"; "lamk"; "ub";
    "th"; "ti"; "tl"]
   (function
      [jl; sco; cu; pw; kw; na; lb; vk; fk; lk; ub; th; ti; tl] ->
        let uj = MATCH_MP cu jl and lbs = CONJUNCTS lb in
        let ak = CONJUNCT1 uj and bv = CONJUNCT2 uj in
        let bk = MATCH_MP vk bv and wj = MATCH_MP kw jl in
        let deq = MATCH_MP divmul (CONJ fk (CONJ ak (CONJ lk (el 2 lbs)))) in
        let k1 = REWRITE_RULE[deq]
                  (MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_SEMILINEAR_SCALAR
                    (CONJ na (CONJ ub (CONJ th (CONJ ti (CONJ lk (CONJ tl
                      (CONJ bk bv)))))))) in
        let k2 = MATCH_MP r3 (CONJ (el 0 lbs) (CONJ (el 1 lbs)
                   (MATCH_MP (SPEC `c:num` pw) jl))) in
        let tgak = MATCH_MP homc (CONJ th ak) in
        let nak = MATCH_MP RING_MUL
                   (CONJ (ISPECL [`k:A ring`; `c:num`] RING_OF_NUM) ak) in
        let idt = MATCH_MP ident2 (CONJ tgak (CONJ wj nak)) in
        REWRITE_TAC[MATCH_MP sco jl] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [idt] THEN
        MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LT THEN
        REWRITE_TAC[na; k1; k2; MATCH_MP RING_SUB (CONJ tgak nak);
                    MATCH_MP RING_SUB (CONJ wj nak)]
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The same for lam = z - 1 and an automorphism with tg z = z^c: then        *)
(* tg lam = z^c - 1 = c lam modulo lam^2.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_SCALAR_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p z sg tg c u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     z IN ring_carrier k /\
     abv (ring_sub k z (ring_1 k)) pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p)
                   (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     (!x. x IN v ==> abv (ring_sub k (tg x) x) < &1) /\
     tg z = ring_pow k z c /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u =
         group_pow (curve_pic0 (k,l) h) u c`,
  let r3 = prove
   (`!x y. &0 < x /\ x < &1 /\ y <= x pow 2 ==> y < x`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LET_TRANS `x pow 2` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 zk lamp base aut ti tz uk up" THEN
  USE_THEN "zk" (fun zk -> LABEL_TAC "lamk"
    (MATCH_MP RING_SUB (CONJ zk (ISPEC `k:A ring` RING_1)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))))) THEN
  K0I_USE_TAC ["cov"; "g0"; "dat"; "uk"] (function
      [c; g; a; uk] ->
        LABEL_TAC "na" (el 0 (CONJUNCTS
          (MATCH_MP CURVE_COVER_K0_RADIUS_FACTS
            (CONJ c (CONJ g (CONJ a uk))))))
    | _ -> NO_TAC) THEN
  USE_THEN "aut" (fun aut ->
    LABEL_TAC "th" (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
      (GEN_REWRITE_RULE I [ring_automorphism]
        (el 1 (CONJUNCTS(GEN_REWRITE_RULE I
          [curve_cover_coordinate_automorphism] aut)))))) THEN
  K0I_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2n"; "pp0"; "pp1"; "lamk"; "lamp"; "base";
    "aut"; "ti"; "uk"; "up"; "av"; "na"; "zk"; "th"; "tz"]
   (function
      [c; g; a; pp; p2; p0; p1; lk; lp; bs; aut; ti; uk; up; av; na; zk;
       th; tz] ->
        let lbs = CONJUNCTS(MATCH_MP ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS
                    (CONJ av (CONJ pp (CONJ p0 (CONJ p1 (CONJ lk lp)))))) in
        let lin = SPEC `c:num`
                   (MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_POW_SUB_1_LINEAR
                     (CONJ na (CONJ zk
                       (MATCH_MP REAL_LT_IMP_LE (el 1 lbs))))) in
        let eq1 = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB th)
                    (CONJ zk (ISPEC `k:A ring` RING_1)) in
        let tgl = REWRITE_RULE[tz; MATCH_MP RING_HOMOMORPHISM_1 th] eq1 in
        let tl = REWRITE_RULE[SYM tgl]
                  (MATCH_MP r3 (CONJ (el 0 lbs) (CONJ (el 1 lbs) lin))) in
        ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_TORSION_SCALAR
          (CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1
            (CONJ lk (CONJ lp (CONJ bs (CONJ aut (CONJ ti (CONJ tl
              (CONJ uk up)))))))))))))))
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_k0_inertia_saved_interface;;
type_invention_error := mg_cover_k0_inertia_saved_tie;;
