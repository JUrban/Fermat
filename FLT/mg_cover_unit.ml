(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE NODE UNIT OF TWO        *)
(* PLACES OF EQUAL DEPTH.                                                    *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over a valued field k, two charts    *)
(* with one residue curve fb, m annuli adom e with parameters t1 e) let p0,  *)
(* p1 be places of the annulus e at which the parameter t1 e takes values    *)
(* ca, cb of the same absolute value. This file proves:                      *)
(*                                                                           *)
(*  1. The ratio (t1 e - cb) / (t1 e - ca) is integral on both charts, with  *)
(*     residue 1 on chart 1 and s (cb / ca) on chart 2; on the annulus e it  *)
(*     has a simple zero at p1, a simple pole at p0 and no other zero or     *)
(*     pole (CURVE_COVER_PARAM_RATIO).                                       *)
(*  2. There are an admissible divisor d' and ONE function fz, integral      *)
(*     with nonzero residue on both charts, with div fz = d' - (p1 - p0);    *)
(*     the reductions of d' on the two charts are the divisors of the two    *)
(*     residues of fz (CURVE_COVER_EQUAL_DEPTH_SCALING). This is the kernel  *)
(*     theorem of FLT/mg_cover_ker.ml in its strong form, for p1 - p0        *)
(*     with b = 0 and lam = 0.                                               *)
(*  3. THE NODE UNIT (CURVE_COVER_EQUAL_DEPTH_NODE_UNIT). The class of       *)
(*     p1 - p0 is good, and its specialization in the glued Pic0 of the      *)
(*     residue curve is the node unit with the value s (ca / cb) at the      *)
(*     node (xs e,xt e) and 1 at the other nodes.                            *)
(*                                                                           *)
(* No hypothesis on the value group is used (the equal depth theorem of      *)
(* FLT/mg_cover_sp.ml needs rational values, and gives the admissible        *)
(* divisor without the function).                                            *)
(*                                                                           *)
(* General lemmas: CURVE_GLUED_NODE_UNIT_OF_FUNCTIONS (the class in the      *)
(* glued Pic0 of an admissible triple whose two divisors are principal is a  *)
(* node unit, read off from the values of the two functions at the nodes);   *)
(* REGULAR_PROLONGATION_RATIO_UNITS.                                         *)
(*                                                                           *)
(* The file needs FLT/mg_cover_ker.ml only; its text is read with num        *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_cover_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := true;;

let mg_cover_unit_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The class in the glued Pic0 of an admissible triple (x1,x2,x3) whose two  *)
(* divisors are the divisors of functions g1, g2 is a node unit: the unit    *)
(* uu with x3(p) g2(SND p) = uu(p) g1(FST p) at every node pair p.           *)
(* The triple (x1,x2,x3 / uu) is glued principal, by g1 and g2 and their     *)
(* values at the nodes.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_NODE_UNIT_OF_FUNCTIONS = prove
 (`!k l (h:A->B) gs x1 x2 x3 g1 g2 uu.
        field_extension (k,l) h /\
        (!p. p IN gs
             ==> curve_place (k,l) h (FST p) /\ curve_place (k,l) h (SND p)) /\
        (!p. p IN gs
             ==> curve_place_degree (k,l) h (FST p) = 1 /\
                 curve_place_degree (k,l) h (SND p) = 1) /\
        (x1,x2,x3) IN curve_glued_admissible (k,l) h gs /\
        g1 IN ring_carrier l /\ ~(g1 = ring_0 l) /\
        g2 IN ring_carrier l /\ ~(g2 = ring_0 l) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag x1 w = curve_ord l w g1 /\
                 dest_frag x2 w = curve_ord l w g2) /\
        uu IN group_carrier
               (product_group gs (\p:(B->bool)#(B->bool). unit_group k)) /\
        (!p. p IN gs
             ==> ring_mul k (x3 p) (curve_eval (k,l) h (SND p) g2) =
                 ring_mul k (uu p) (curve_eval (k,l) h (FST p) g1))
        ==> right_coset (curve_gluing_group (k,l) h gs)
              (curve_glued_principal (k,l) h gs INTER
               curve_glued_admissible (k,l) h gs) (x1,x2,x3) =
            curve_glued_node_unit (k,l) h gs uu`,
  let alg = prove
   (`!(k:A ring) x3 uu a b.
        field k /\ x3 IN ring_carrier k /\ uu IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(uu = ring_0 k) /\ ~(b = ring_0 k) /\
        ring_mul k x3 b = ring_mul k uu a
        ==> ring_mul k x3 (ring_inv k uu) = ring_div k a b`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe pl dg adm g1 g1z g2 g2z dv uu nv" THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  USE_THEN "adm" (MP_TAC o REWRITE_RULE
   [curve_glued_admissible; IN_ELIM_THM; FST; SND]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2
   (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "nz")))) THEN
  SUBGOAL_THEN
   `!p. p IN gs
        ==> ring_unit k ((x3:(B->bool)#(B->bool)->A) p) /\
            ring_unit k ((uu:(B->bool)#(B->bool)->A) p)`
  (LABEL_TAC "un") THENL
   [USE_THEN "xc" MP_TAC THEN USE_THEN "uu" MP_TAC THEN
    REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
                IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),
     (uu:(B->bool)#(B->bool)->A)) IN
    curve_glued_admissible (k,l) (h:A->B) gs`
  (LABEL_TAC "yadm") THENL
   [REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; FST; SND;
                CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0] THEN
    REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS] THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE];
    ALL_TAC] THEN
  REWRITE_TAC[curve_glued_node_unit] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      REWRITE_TAC[cgp_admissible_subgroup] THEN
      MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
      USE_THEN "xc" ACCEPT_TAC;
      USE_THEN "yadm" MP_TAC THEN
      SIMP_TAC[curve_glued_admissible; IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_INTER] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN
    ASM_REWRITE_TAC[cgp_admissible_subgroup];
    DISCH_THEN(LABEL_TAC "zadm")] THEN
  REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "zadm" MP_TAC THEN
    SIMP_TAC[curve_glued_admissible; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[group_div; cgp_gluing_ops; FST; SND;
    FRAG_MODULE `frag_add (d:(B->bool)frag) (frag_neg frag_0) = d`] THEN
  MAP_EVERY EXISTS_TAC
   [`g1:B`; `g2:B`;
    `\p:(B->bool)#(B->bool). curve_eval (k,l) (h:A->B) (FST p) g1`;
    `\p:(B->bool)#(B->bool). curve_eval (k,l) (h:A->B) (SND p) g2`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
  USE_THEN "pl" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(p:(B->bool)#(B->bool)) IN gs`)) THEN
  USE_THEN "dg" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(p:(B->bool)#(B->bool)) IN gs`)) THEN
  USE_THEN "nz" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(p:(B->bool)#(B->bool)) IN gs`)) THEN
  USE_THEN "un" (STRIP_ASSUME_TAC o
    REWRITE_RULE[MATCH_MP FIELD_UNIT (ASSUME `field (k:A ring)`)] o
    C MATCH_MP (ASSUME `(p:(B->bool)#(B->bool)) IN gs`)) THEN
  SUBGOAL_THEN
   `curve_ord l (FST(p:(B->bool)#(B->bool))) (g1:B) = &0 /\
    curve_ord l (SND p) (g2:B) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "dv" (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME
       `curve_place (k,l) (h:A->B) (FST(p:(B->bool)#(B->bool)))`));
      USE_THEN "dv" (MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME
       `curve_place (k,l) (h:A->B) (SND(p:(B->bool)#(B->bool)))`))] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(g1:B) IN FST(p:(B->bool)#(B->bool)) /\ (g2:B) IN SND p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_eval (k,l) (h:A->B) (FST(p:(B->bool)#(B->bool))) g1 =
      ring_0 k) /\
    ~(curve_eval (k,l) h (SND p) g2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; CURVE_EVAL_IN_CARRIER];
    ASM_SIMP_TAC[FIELD_UNIT; CURVE_EVAL_IN_CARRIER];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CURVE_EVAL_NEAR THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CURVE_EVAL_NEAR THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RESTRICTION] THEN MATCH_MP_TAC alg THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    USE_THEN "nv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 1. THE RATIO OF TWO SHIFTED PARAMETERS OF AN ANNULUS.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let p0, p1 be places of the annulus e at which the parameter t1 e takes   *)
(* values ca, cb of the same absolute value. The function                    *)
(* (t1 e - cb) / (t1 e - ca) is a unit on both charts: its residue on chart  *)
(* 1 is 1, and on chart 2 it is s (cb / ca), since t1 e = q e / t2 e gives   *)
(* (t1 e - cb) / (t1 e - ca) = (cb / ca) (t2 e - q e / cb) / (t2 e - q e /   *)
(* ca). On the annulus it has a simple zero at p1, a simple pole at p0 and   *)
(* no other zero or pole.                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PARAM_RATIO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt e p0 p1.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     e < m /\ p0 IN adom e /\ p1 IN adom e /\
     abv(curve_eval (k,l) h p0 (t1 e)) = abv(curve_eval (k,l) h p1 (t1 e))
     ==> ?gf. gf IN ring_carrier l /\ ~(gf = ring_0 l) /\
              gf IN w1 /\ r1 gf = ring_1 fb /\
              gf IN w2 /\
              r2 gf = s(ring_div k (curve_eval (k,l) h p1 (t1 e))
                                   (curve_eval (k,l) h p0 (t1 e))) /\
              !P. P IN adom e
                  ==> curve_ord l P gf =
                      (if P = p1 then &1 else &0) -
                      (if P = p0 then &1 else &0)`,
  let alg = prove
   (`!(l:B ring) ta tb ha hb hma hmb hc.
        field l /\ ta IN ring_carrier l /\ tb IN ring_carrier l /\
        ha IN ring_carrier l /\ hb IN ring_carrier l /\
        hma IN ring_carrier l /\ hmb IN ring_carrier l /\
        hc IN ring_carrier l /\
        ring_mul l ha hma = ring_mul l tb ta /\
        ring_mul l hb hmb = ring_mul l tb ta /\
        ring_mul l hc ha = hb /\
        ~(tb = ring_0 l) /\ ~(ha = ring_0 l) /\
        ~(ring_sub l ta ha = ring_0 l) /\
        ~(ring_sub l tb hma = ring_0 l)
        ==> ring_div l (ring_sub l ta hb) (ring_sub l ta ha) =
            ring_mul l hc
             (ring_div l (ring_sub l tb hmb) (ring_sub l tb hma))`,
    FIELD_TAC)
  and fdiv = prove
   (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_mul k (ring_div k a b) (ring_div k b a) = ring_1 k /\
            ring_mul k (ring_div k a b) b = a`,
    FIELD_TAC)
  and rdiv = prove
   (`!(k:A ring) (l:B ring) (h:A->B) v (fb:C ring) s w r x y.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\ y IN w /\ ~(r y = ring_0 fb) /\ r x = r y
        ==> ring_div l x y IN w /\ r(ring_div l x y) = ring_1 fb`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `y:B`] REGULAR_PROLONGATION_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS th) in
      MP_TAC(SPECL [`x:B`; `ring_inv l (y:B)`] (el 8 ths)) THEN
      MP_TAC(SPEC `y:B` (el 3 ths))) THEN
    ASM_REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov em p0 p1 eq" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 4 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 5 ths; el 6 ths; el 7 ths;
      el 13 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th)
      (ASSUME `(e:num) < m`)) in
    LABEL_TAC "an1" (el 0 ths) THEN
    MAP_EVERY ASSUME_TAC [el 2 ths; el 3 ths] THEN
    LABEL_TAC "at1" (el 5 ths) THEN LABEL_TAC "at2" (el 6 ths)) THEN
  USE_THEN "at1" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus_attached] th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 2 ths]) THEN
  USE_THEN "at2" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus_attached] th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 2 ths]) THEN
  ABBREV_TAC `ca = curve_eval (k,l) (h:A->B) p0 (t1 (e:num))` THEN
  ABBREV_TAC `cb = curve_eval (k,l) (h:A->B) p1 (t1 (e:num))` THEN
  USE_THEN "an1" (fun th ->
    let cl = el 4 (CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus] th)) in
    MP_TAC(MATCH_MP cl (ASSUME `(p1:B->bool) IN adom (e:num)`)) THEN
    MP_TAC(MATCH_MP cl (ASSUME `(p0:B->bool) IN adom (e:num)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ma:A` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "ma0")
           (LABEL_TAC "qa" o SYM))))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `mb:A` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "mb0")
           (LABEL_TAC "qb" o SYM))))))))) THEN
  SUBGOAL_THEN
   `(ca:A) IN ring_carrier k /\ (cb:A) IN ring_carrier k /\
    (ma:A) IN ring_carrier k /\ (mb:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ma:A = ring_0 k) /\ ~(mb:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (ma:A) IN v) /\ ~(ring_inv k (mb:A) IN v)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l) /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> h(ring_mul k x y) = ring_mul l (h x) (h y)) /\
    (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(h x = ring_0 l))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hin") (CONJUNCTS_THEN2 (LABEL_TAC "hmul")
    (LABEL_TAC "hnz"))) THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0;
                    FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) ca) (h(ma:A)) = ring_mul l (t2 (e:num)) (t1 e) /\
    ring_mul l (h(cb:A)) (h(mb:A)) = ring_mul l (t2 e) (t1 e)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ta") (LABEL_TAC "tb")) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "qa" (SUBST1_TAC o SYM);
      REMOVE_THEN "qb" (SUBST1_TAC o SYM)] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "hmul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `(xs:num->C->bool) e`; `(t1:num->B) e`;
    `ca:A`] REGULAR_PROLONGATION_PARAM_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `za = ring_sub l ((t1:num->B) e) (h(ca:A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2
   (LABEL_TAC "a1r") (LABEL_TAC "t1r"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `(xs:num->C->bool) e`; `(t1:num->B) e`;
    `cb:A`] REGULAR_PROLONGATION_PARAM_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `zb = ring_sub l ((t1:num->B) e) (h(cb:A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b1r")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `(xt:num->C->bool) e`; `(t2:num->B) e`;
    `ma:A`] REGULAR_PROLONGATION_PARAM_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ya = ring_sub l ((t2:num->B) e) (h(ma:A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a2") (CONJUNCTS_THEN2
   (LABEL_TAC "a2r") (LABEL_TAC "t2r"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `(xt:num->C->bool) e`; `(t2:num->B) e`;
    `mb:A`] REGULAR_PROLONGATION_PARAM_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `yb = ring_sub l ((t2:num->B) e) (h(mb:A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b2r")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `zb:B`; `za:B`] rdiv) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g1r")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `yb:B`; `ya:B`] rdiv) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y2") (LABEL_TAC "y2r")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `za:B`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `zb:B`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `ya:B`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `(t1:num->B) e`]
   REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `(t2:num->B) e`]
   REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `uc = ring_div k (cb:A) ca` THEN
  MP_TAC(ISPECL [`k:A ring`; `cb:A`; `ca:A`] fdiv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `cb:A`; `ca:A`] RING_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(uc:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) uc = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `uc:A`; `ca:A`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `ca:A`]
      ABSOLUTE_VALUE_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(abv:A->real) cb` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(uc:A) IN v /\ ring_inv k uc IN v` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `uc:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    STRIP_ASSUME_TAC(MATCH_MP (el 2 ths) (ASSUME `(uc:A) IN v`)) THEN
    LABEL_TAC "mul2" (el 0 ths) THEN LABEL_TAC "rin2" (el 1 ths)) THEN
  USE_THEN "rin2" (MP_TAC o C MATCH_MP (ASSUME `(h:A->B) uc IN w2`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> USE_THEN "hin" (ASSUME_TAC o C MATCH_MP (ASSUME t)))
   [`(ca:A) IN ring_carrier k`; `(cb:A) IN ring_carrier k`;
    `(ma:A) IN ring_carrier k`; `(mb:A) IN ring_carrier k`;
    `(uc:A) IN ring_carrier k`] THEN
  USE_THEN "hnz" (ASSUME_TAC o C MATCH_MP (CONJ
   (ASSUME `(ca:A) IN ring_carrier k`) (ASSUME `~(ca:A = ring_0 k)`))) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) uc) (h(ca:A)) = h(cb:A)`
  ASSUME_TAC THENL
   [USE_THEN "hmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
     (ASSUME `(uc:A) IN ring_carrier k`)
     (ASSUME `(ca:A) IN ring_carrier k`)))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(t1:num->B) e`; `(t2:num->B) e`; `(h:A->B) ca`;
    `(h:A->B) cb`; `(h:A->B) ma`; `(h:A->B) mb`; `(h:A->B) uc`] alg) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gid") THEN
  USE_THEN "mul2" (MP_TAC o C MATCH_MP (CONJ
   (ASSUME `(h:A->B) uc IN w2`)
   (ASSUME `ring_div l (yb:B) ya IN w2`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m2") (LABEL_TAC "m2r")) THEN
  REMOVE_THEN "gid" (fun gid ->
    SUBGOAL_THEN
     `ring_div l (zb:B) za IN w2 /\
      (r2:B->C) (ring_div l zb za) = s(uc:A)`
    STRIP_ASSUME_TAC THENL
     [SUBST1_TAC gid THEN ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC]) THEN
  SUBGOAL_THEN
   `ring_div l (zb:B) za IN ring_carrier l /\
    ~(ring_div l zb za = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC REGULAR_PROLONGATION_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `p1:B->bool`] CURVE_ANNULUS_PARAM_SUB_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ob1") (LABEL_TAC "ob")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `p0:B->bool`] CURVE_ANNULUS_PARAM_SUB_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oa1") (LABEL_TAC "oa")) THEN
  EXISTS_TAC `ring_div l (zb:B) za` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
   [USE_THEN "an1" (fun th -> MATCH_MP_TAC(el 0
      (CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus] th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `zb:B`; `za:B`]
   CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [ASM_CASES_TAC `P:B->bool = p1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ob" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(P:B->bool) IN adom (e:num)`)
     (ASSUME `~(P:B->bool = p1)`))]);
    ASM_CASES_TAC `P:B->bool = p0` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "oa" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(P:B->bool) IN adom (e:num)`)
     (ASSUME `~(P:B->bool = p0)`))])]);;

(* ========================================================================= *)
(* 2. THE NODE UNIT OF TWO PLACES OF EQUAL DEPTH.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two nonzero elements a, b of k of the same absolute value: a / b and      *)
(* b / a lie in v, and their residues are inverse to each other.             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RATIO_UNITS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r a b.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!c. c IN ring_carrier k ==> (c IN v <=> abv c <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ abv a = abv b
        ==> ring_div k a b IN v /\ ring_div k b a IN v /\
            s(ring_div k a b) IN ring_carrier fb /\
            s(ring_div k b a) IN ring_carrier fb /\
            ring_mul fb (s(ring_div k a b)) (s(ring_div k b a)) = ring_1 fb`,
  let fdiv = prove
   (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_mul k (ring_div k a b) (ring_div k b a) = ring_1 k /\
            ring_mul k (ring_div k a b) b = a`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `ua = ring_div k (a:A) b` THEN
  ABBREV_TAC `ub = ring_div k (b:A) a` THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] fdiv) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `a:A`] fdiv) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RING_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `a:A`] RING_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `(abv:A->real) ua = &1 /\ abv (ub:A) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `ua:A`; `b:A`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `ub:A`; `a:A`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `b:A`]
      ABSOLUTE_VALUE_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `(abv:A->real) b` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ua:A) IN v /\ (ub:A) IN v` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    STRIP_ASSUME_TAC(MATCH_MP (el 2 ths) (ASSUME `(ua:A) IN v`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP (el 2 ths) (ASSUME `(ub:A) IN v`)) THEN
    LABEL_TAC "mul" (el 0 ths) THEN LABEL_TAC "rin" (el 1 ths)) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) ua) (h (ub:A)) = ring_1 l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_MUL th)
      (CONJ (ASSUME `(ua:A) IN ring_carrier k`)
            (ASSUME `(ub:A) IN ring_carrier k`)))]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o C MATCH_MP (CONJ
   (ASSUME `(h:A->B) ua IN w`) (ASSUME `(h:A->B) ub IN w`))) THEN
  USE_THEN "rin" (MP_TAC o C MATCH_MP (ASSUME `(h:A->B) ua IN w`)) THEN
  USE_THEN "rin" (MP_TAC o C MATCH_MP (ASSUME `(h:A->B) ub IN w`)) THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o
    MATCH_MP REGULAR_PROLONGATION_HOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EQUAL DEPTH, WITH THE FUNCTION. For two places p0, p1 of one annulus at   *)
(* which the parameter has the same absolute value there are an admissible   *)
(* divisor d' and ONE function fz, integral with nonzero residue on both     *)
(* charts, with div fz = d' - (p1 - p0); the two reductions of d' are the    *)
(* divisors of the two residues of fz. This is the kernel theorem for        *)
(* p1 - p0 with b = 0 and lam = 0: the two scalings it returns have the      *)
(* same absolute value, so one of them serves both charts. No hypothesis on  *)
(* the value group.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_EQUAL_DEPTH_SCALING = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt e p0 p1.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     e < m /\ p0 IN adom e /\ p1 IN adom e /\
     abv(curve_eval (k,l) h p0 (t1 e)) = abv(curve_eval (k,l) h p1 (t1 e))
     ==> ?fz d'.
           fz IN w1 /\ ~(r1 fz = ring_0 fb) /\
           fz IN w2 /\ ~(r2 fz = ring_0 fb) /\
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d' /\
           frag_sub (frag_sub (frag_of p1) (frag_of p0)) d' IN
           curve_principal_divisors (k,l) h /\
           (!P. curve_place (k,l) h P
                ==> curve_ord l P fz =
                    dest_frag d' P -
                    dest_frag (frag_sub (frag_of p1) (frag_of p0)) P) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                ==> dest_frag (curve_chart_reduction (dom1,pm1) d') y =
                    curve_ord fb y (r1 fz) /\
                    dest_frag (curve_chart_reduction (dom2,pm2) d') y =
                    curve_ord fb y (r2 fz))`,
  let fdiv = prove
   (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_mul k (ring_div k a b) (ring_div k b a) = ring_1 k /\
            ring_mul k (ring_div k a b) b = a`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov em p0 p1 eq" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 4 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 4 ths; el 6 ths; el 7 ths;
      el 8 ths; el 10 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1" (el 1 ths) THEN LABEL_TAC "n2" (el 2 ths)) THEN
  USE_THEN "cov" (fun th ->
    let th1 = MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th in
    STRIP_ASSUME_TAC(MATCH_MP th1 (CONJ (ASSUME `(e:num) < m`)
      (ASSUME `(p0:B->bool) IN adom (e:num)`))) THEN
    STRIP_ASSUME_TAC(MATCH_MP th1 (CONJ (ASSUME `(e:num) < m`)
      (ASSUME `(p1:B->bool) IN adom (e:num)`)))) THEN
  SUBGOAL_THEN
   `!i. i < m
        ==> ((p0:B->bool) IN adom i <=> i = e) /\
            ((p1:B->bool) IN adom i <=> i = e)`
  (LABEL_TAC "ain") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "cov" (fun th -> MATCH_MP_TAC(CONJUNCT1
        (MATCH_MP CURVE_COVER_ANNULUS_UNIQUE th))) THEN
      EXISTS_TAC `p0:B->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "cov" (fun th -> MATCH_MP_TAC(CONJUNCT1
        (MATCH_MP CURVE_COVER_ANNULUS_UNIQUE th))) THEN
      EXISTS_TAC `p1:B->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub (frag_of (p1:B->bool)) (frag_of p0) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h (frag_sub (frag_of p1) (frag_of p0)) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support (frag_of (p1:B->bool)) UNION
                  frag_support (frag_of (p0:B->bool))` THEN
      REWRITE_TAC[FRAG_SUPPORT_SUB] THEN REWRITE_TAC[FRAG_SUPPORT_OF] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_SING; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_chart_reduction
     ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool)))
     (frag_sub (frag_of (p1:B->bool)) (frag_of p0)) = frag_0 /\
    curve_chart_reduction
     ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool)))
     (frag_sub (frag_of p1) (frag_of p0)) = frag_0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_OF] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < m
        ==> isum {P | P IN frag_support
                        (frag_sub (frag_of (p1:B->bool)) (frag_of p0)) /\
                      P IN adom i}
                 (dest_frag (frag_sub (frag_of p1) (frag_of p0))) = &0`
  (LABEL_TAC "nm") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[FRAG_MASS_SUB; FRAG_MASS_OF] THEN
    USE_THEN "ain" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_sub (frag_of (p1:B->bool)) (frag_of p0)`;
    `\i:num. (&0:int)`; `&0:real`] CURVE_COVER_KERNEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[FRAG_WEIGHT_SUB; FRAG_WEIGHT_OF] THEN
      USE_THEN "ain" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      ASM_CASES_TAC `i:num = e` THEN ASM_REWRITE_TAC[int_of_num_th] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[ISUM_0; CURVE_DIVISOR_DEGREE_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `d':(B->bool)frag` (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;1;2;3;4;5;6;7;8;9] THEN
      LABEL_TAC "lg" (el 10 ths) THEN LABEL_TAC "no" (el 11 ths) THEN
      LABEL_TAC "dfp" (el 13 ths) THEN LABEL_TAC "adm" (el 14 ths) THEN
      LABEL_TAC "pr" (el 15 ths) THEN LABEL_TAC "o1" (el 16 ths) THEN
      LABEL_TAC "o2" (el 17 ths)))))) THEN
  SUBGOAL_THEN `(abv:A->real) c1 = abv c2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(abv:A->real) c1`; `(abv:A->real) c2`] LOG_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "lg" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c1) f` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`; `c2:A`; `c1:A`]
   REGULAR_PROLONGATION_SCALING_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `uq = ring_div k (c1:A) c2` THEN
  SUBGOAL_THEN `(uq:A) IN ring_carrier k /\ ring_mul k uq c2 = c1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c1:A`; `c2:A`] RING_DIV) THEN
    MP_TAC(ISPECL [`k:A ring`; `c1:A`; `c2:A`] fdiv) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) uq) (ring_mul l (h(c2:A)) f) = fz`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let hm = MATCH_MP RING_HOMOMORPHISM_MUL th in
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ th (ASSUME `(uq:A) IN ring_carrier k`))) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ th (ASSUME `(c2:A) IN ring_carrier k`))) THEN
      MP_TAC(MATCH_MP hm (CONJ (ASSUME `(uq:A) IN ring_carrier k`)
                               (ASSUME `(c2:A) IN ring_carrier k`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> curve_ord fb y ((r2:B->C) fz) =
            curve_ord fb y (r2 (ring_mul l ((h:A->B) c2) f))`
  (LABEL_TAC "so") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `y:C->bool`;
      `ring_mul l ((h:A->B) c2) f`; `uq:A`]
     REGULAR_PROLONGATION_SCALING_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let th1 = MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)
               (ASSUME `curve_cover_admissible (v:A->bool) (fb:C ring,s)
                          ((dom1:(B->bool)->bool),pm1) (dom2,pm2) d'`) in
    LABEL_TAC "nz" (last(CONJUNCTS(REWRITE_RULE
     [curve_glued_admissible; IN_ELIM_THM; curve_cover_glue; FST; SND;
      FORALL_IN_CURVE_COVER_NODES] th1)))) THEN
  MAP_EVERY EXISTS_TAC [`fz:B`; `d':(B->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c1:A`; `f:B`]
     CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dfp" (SUBST1_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_CASES_TAC `(y:C->bool) IN nodes1` THENL
     [USE_THEN "n1" (MP_TAC o C MATCH_MP
       (ASSUME `(y:C->bool) IN nodes1`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      USE_THEN "nz" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      USE_THEN "no" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      USE_THEN "nm" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      INT_ARITH_TAC;
      USE_THEN "o1" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb)
                            I (y:C->bool)`)
       (ASSUME `~((y:C->bool) IN nodes1)`))]) THEN
      ASM_REWRITE_TAC[DEST_FRAG_0] THEN INT_ARITH_TAC];
    USE_THEN "so" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb)
                          I (y:C->bool)`)]) THEN
    ASM_CASES_TAC `(y:C->bool) IN nodes2` THENL
     [USE_THEN "n2" (MP_TAC o C MATCH_MP
       (ASSUME `(y:C->bool) IN nodes2`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      USE_THEN "nz" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      USE_THEN "no" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
      INT_ARITH_TAC;
      USE_THEN "o2" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb)
                            I (y:C->bool)`)
       (ASSUME `~((y:C->bool) IN nodes2)`))]) THEN
      ASM_REWRITE_TAC[DEST_FRAG_0] THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* THE NODE UNIT OF TWO PLACES OF EQUAL DEPTH. For two places p0, p1 of the  *)
(* annulus e at which the parameter t1 e takes values ca, cb of the same     *)
(* absolute value, the class of p1 - p0 is good, and its specialization is   *)
(* the node unit with the value s (ca / cb) at the node (xs e,xt e) and 1    *)
(* at the other nodes. Proof: let fz and d' be as in the theorem before,     *)
(* with residues g1, g2 on the two charts, and gf the ratio (t1 e - cb) /    *)
(* (t1 e - ca). On an annulus other than e the function fz has no zero or    *)
(* pole, so g1 and g2 take the same value at its two nodes; on the annulus   *)
(* e the same holds for gf * fz, whose residues are g1 and s (cb / ca) g2.   *)
(* So the gluing datum of d' differs from the triple (0,0,unit) by the       *)
(* glued principal triple of g1, g2. No hypothesis on the value group.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_EQUAL_DEPTH_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt e p0 p1.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     e < m /\ p0 IN adom e /\ p1 IN adom e /\
     abv(curve_eval (k,l) h p0 (t1 e)) = abv(curve_eval (k,l) h p1 (t1 e))
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0})
             (frag_sub (frag_of p1) (frag_of p0))) /\
         curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0})
             (frag_sub (frag_of p1) (frag_of p0))) =
         curve_glued_node_unit (subfield_generated fb (IMAGE s v),fb) I
           (curve_cover_nodes m (xs,xt))
           (RESTRICTION (curve_cover_nodes m (xs,xt))
             (\p. if p = (xs e,xt e)
                  then s(ring_div k (curve_eval (k,l) h p0 (t1 e))
                                    (curve_eval (k,l) h p1 (t1 e)))
                  else ring_1 fb))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov em p0 p1 eq" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 4 ths; el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 3 ths; el 5 ths; el 6 ths; el 7 ths;
      el 8 ths; el 10 ths] THEN
    LABEL_TAC "dg1" (el 12 ths)) THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let n1,n2 = CONJ_PAIR(MATCH_MP CURVE_COVER_NODES_PLACES th) in
    ASSUME_TAC n1 THEN ASSUME_TAC n2 THEN
    LABEL_TAC "npl" (REWRITE_RULE[FORALL_IN_CURVE_COVER_NODES; FST; SND]
      n1)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "xinj" (el 3 ths) THEN LABEL_TAC "tinj" (el 4 ths)) THEN
  SUBGOAL_THEN
   `!i. i < m
        ==> ((xs:num->C->bool) i = xs e <=> i = e) /\
            ((xt:num->C->bool) i = xt e <=> i = e)`
  (LABEL_TAC "xeq") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "xinj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      DISCH_TAC THEN REMOVE_THEN "tinj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    REMOVE_THEN "xinj" (K ALL_TAC) THEN REMOVE_THEN "tinj" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!i. i < m
        ==> ((p0:B->bool) IN adom i <=> i = e) /\
            ((p1:B->bool) IN adom i <=> i = e)`
  (LABEL_TAC "ain") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "cov" (fun th -> MATCH_MP_TAC(CONJUNCT1
        (MATCH_MP CURVE_COVER_ANNULUS_UNIQUE th))) THEN
      EXISTS_TAC `p0:B->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "cov" (fun th -> MATCH_MP_TAC(CONJUNCT1
        (MATCH_MP CURVE_COVER_ANNULUS_UNIQUE th))) THEN
      EXISTS_TAC `p1:B->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `e:num`; `p0:B->bool`;
    `p1:B->bool`] CURVE_COVER_EQUAL_DEPTH_SCALING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fz:B` (X_CHOOSE_THEN `d':(B->bool)frag`
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;1;2;3;4] THEN
      LABEL_TAC "pr" (el 5 ths) THEN LABEL_TAC "of" (el 6 ths) THEN
      LABEL_TAC "dv" (el 7 ths)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `e:num`; `p0:B->bool`;
    `p1:B->bool`] CURVE_COVER_PARAM_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;1;2;3;4;5] THEN
      LABEL_TAC "og" (el 6 ths))) THEN
  USE_THEN "cov" (fun th ->
    let an = CONJUNCT1(MATCH_MP
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th)
      (ASSUME `(e:num) < m`)) in
    let cl = el 4 (CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus] an)) in
    ASSUME_TAC(el 4 (CONJUNCTS(MATCH_MP cl
      (ASSUME `(p0:B->bool) IN adom (e:num)`)))) THEN
    ASSUME_TAC(el 4 (CONJUNCTS(MATCH_MP cl
      (ASSUME `(p1:B->bool) IN adom (e:num)`)))) THEN
    LABEL_TAC "apl" (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus]
      an)))) THEN
  ABBREV_TAC `ca = curve_eval (k,l) (h:A->B) p0 (t1 (e:num))` THEN
  ABBREV_TAC `cb = curve_eval (k,l) (h:A->B) p1 (t1 (e:num))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `ca:A`; `cb:A`]
   REGULAR_PROLONGATION_RATIO_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["ca"; "cb"] THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `ua = ring_div k (ca:A) cb` THEN
  ABBREV_TAC `ub = ring_div k (cb:A) ca` THEN
  STRIP_TAC THEN
  USE_THEN "cov" (fun th ->
    let acs = CONJUNCTS(MATCH_MP
      (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th)
      (ASSUME `curve_cover_admissible (v:A->bool) (fb:C ring,s)
                 ((dom1:(B->bool)->bool),pm1) (dom2,pm2) d'`)) in
    ASSUME_TAC(el 0 acs) THEN
    ASSUME_TAC(REWRITE_RULE[curve_cover_glue] (el 2 acs)) THEN
    LABEL_TAC "spd" (el 3 acs) THEN
    LABEL_TAC "nz" (last(CONJUNCTS(REWRITE_RULE
     [curve_glued_admissible; IN_ELIM_THM; curve_cover_glue; FST; SND;
      FORALL_IN_CURVE_COVER_NODES] (el 2 acs))))) THEN
  USE_THEN "cov" (LABEL_TAC "ga" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor
     ((dom1:(B->bool)->bool),(dom2:(B->bool)->bool)) (d':(B->bool)frag)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_cover_admissible (v:A->bool) (fb:C ring,s)
        ((dom1:(B->bool)->bool),pm1) (dom2,pm2) d'` THEN
    REWRITE_TAC[curve_cover_admissible] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `fz:B`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(r1:B->C) fz IN ring_carrier fb /\ (r2:B->C) fz IN ring_carrier fb /\
    ring_mul l gf fz IN w1 /\ r1(ring_mul l gf fz) = r1 fz /\
    ring_mul l gf fz IN w2 /\
    r2(ring_mul l gf fz) = ring_mul fb ((s:A->C) ub) (r2 fz)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (ASSUME
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w1,r1)`)) THEN
    MP_TAC(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (ASSUME
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w2,r2)`)) THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
      let c1 = CONJUNCTS th1 and c2 = CONJUNCTS th2 in
      MP_TAC(MATCH_MP (el 8 c2) (CONJ (ASSUME `(gf:B) IN w2`)
                                      (ASSUME `(fz:B) IN w2`))) THEN
      MP_TAC(MATCH_MP (el 8 c1) (CONJ (ASSUME `(gf:B) IN w1`)
                                      (ASSUME `(fz:B) IN w1`))) THEN
      MP_TAC(MATCH_MP (el 3 c2) (ASSUME `(fz:B) IN w2`)) THEN
      MP_TAC(MATCH_MP (el 3 c1) (ASSUME `(fz:B) IN w1`)))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < m /\ ~(i = e)
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       ((xs:num->C->bool) i) ((r1:B->C) fz) =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       ((xt:num->C->bool) i) ((r2:B->C) fz)`
  (LABEL_TAC "vo") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPECL [`i:num`; `fz:B`] o MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
       [USE_THEN "cov" (fun th -> MP_TAC(MATCH_MP
          (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th)
          (CONJ (ASSUME `(i:num) < m`)
                (ASSUME `(P:B->bool) IN adom (i:num)`)))) THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(P:B->bool = p1) /\ ~(P = p0)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        USE_THEN "ain" (MP_TAC o C MATCH_MP (ASSUME `(i:num) < m`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "of" (SUBST1_TAC o C MATCH_MP
       (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
      USE_THEN "ga" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_cover_good_divisor
          ((dom1:(B->bool)->bool),(dom2:(B->bool)->bool))
          (d':(B->bool)frag)`)
       (CONJ (ASSUME `(i:num) < m`)
             (ASSUME `(P:B->bool) IN adom (i:num)`)))]) THEN
      ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
       (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) o
     CONJUNCT2 o CONJUNCT2) THEN
    REFL_TAC;
    ALL_TAC] THEN
  USE_THEN "npl" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "dg1" (ASSUME_TAC o C MATCH_MP (ASSUME
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xt:num->C->bool) e)`)) THEN
  SUBGOAL_THEN `(s:A->C) ub IN IMAGE s v` ASSUME_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) ub IN (xt:num->C->bool) e` ASSUME_TAC THENL
   [MP_TAC(SPEC `(s:A->C) ub` (el 6 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP
     (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                          ((xt:num->C->bool) e)`))))) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r2:B->C) fz IN (xt:num->C->bool) e` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) e`; `(r2:B->C) fz`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "dv" (fun th -> REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) e)`)))]) THEN
    USE_THEN "nz" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]) THEN
    REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((xs:num->C->bool) e) ((r1:B->C) fz) =
    ring_mul fb (s (ub:A))
     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                 ((xt:num->C->bool) e) ((r2:B->C) fz))`
  (LABEL_TAC "ve") THENL
   [USE_THEN "cov" (MP_TAC o SPECL [`e:num`; `ring_mul l (gf:B) fz`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "apl" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN adom (e:num)`)) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `fz:B`]
       CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "og" (SUBST1_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN adom (e:num)`)) THEN
      USE_THEN "of" (SUBST1_TAC o C MATCH_MP
       (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
      USE_THEN "ga" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_cover_good_divisor
          ((dom1:(B->bool)->bool),(dom2:(B->bool)->bool))
          (d':(B->bool)frag)`)
       (CONJ (ASSUME `(e:num) < m`)
             (ASSUME `(P:B->bool) IN adom (e:num)`)))]) THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
      REPEAT COND_CASES_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
       (SUBST1_TAC o SYM) SUBST1_TAC))) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) e`; `(s:A->C) ub`; `(r2:B->C) fz`]
     CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) e`; `(s:A->C) ub`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[I_THM; el 5 (CONJUNCTS SUBFIELD_GENERATED)] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A->C) ua = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`fb:C ring`; `(s:A->C) ub`] RING_MUL_LZERO) THEN
    MP_TAC(ISPEC `fb:C ring` FIELD_NONTRIVIAL) THEN
    UNDISCH_TAC `ring_mul fb ((s:A->C) ua) (s (ub:A)) = ring_1 fb` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y gx. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                      (y:C->bool) (gx:C) IN ring_carrier fb`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_sub (frag_of (p1:B->bool)) (frag_of p0)`; `d':(B->bool)frag`]
   CURVE_PIC0_COSET_EQ_OF_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_good_class] THEN
    EXISTS_TAC `d':(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "spd" SUBST1_TAC THEN REWRITE_TAC[curve_cover_glue] THEN
  MATCH_MP_TAC CURVE_GLUED_NODE_UNIT_OF_FUNCTIONS THEN
  MAP_EVERY EXISTS_TAC [`(r1:B->C) fz`; `(r2:B->C) fz`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
                IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `subfield_generated fb (IMAGE (s:A->C) v)`
        RING_UNIT_1) THEN
      REWRITE_TAC[SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES; FST; SND] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((xs:num->C->bool) i,(xt:num->C->bool) i) IN
    curve_cover_nodes m (xs,xt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; PAIR_EQ;
                  el 5 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  USE_THEN "xeq" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < m`)]) THEN
  ASM_CASES_TAC `i:num = e` THEN ASM_REWRITE_TAC[] THENL
   [REMOVE_THEN "ve" (K ALL_TAC) THEN ASM_SIMP_TAC[RING_MUL_ASSOC];
    USE_THEN "vo" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(i:num) < m`) (ASSUME `~(i:num = e)`))])]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_unit_saved_interface;;
type_invention_error := mg_cover_unit_saved_tie;;
