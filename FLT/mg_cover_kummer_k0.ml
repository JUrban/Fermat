(* ========================================================================= *)
(* The kernel K0 of the specialization of a two-component covering over a    *)
(* residue curve of genus 0, for a covering over an algebraic closure k of Q *)
(* with a valuation ring over a prime p <> 2: the points of K0 rational over *)
(* a local layer.                                                            *)
(*                                                                           *)
(* K0 with its coordinates is a group with coordinates in the sense of       *)
(* FLT/mg_cover_kummer_coords.ml (CURVE_COVER_K0_KUMMER_COORDINATES:         *)
(* the coordinate map is a bijection onto the t-tuples of the maximal ideal, *)
(* the radius is the largest absolute value of a coordinate, and the laws of *)
(* the group in the coordinates are the statements on the levels, on the     *)
(* elements killed by p, on the p-divisibility and on the small root), and   *)
(* the group G_f of the local layer f acts on it through the automorphisms   *)
(* of the function field over it (CURVE_COVER_K0_KUMMER_LAYER_ACTION: the    *)
(* map on divisor classes is a homomorphism). Hence                          *)
(*  - the points of K0 fixed by G_f have p^t q^((p - 1) t) classes modulo    *)
(*    p-th powers of such points, q = p^f (CURVE_COVER_K0_LAYER_INDEX);      *)
(*  - for every t-tuple bt of elements of k whose p-th powers are units of   *)
(*    the layer there is a point w of K0 with w^p fixed by G_f whose Kummer  *)
(*    character has the coordinates s |-> s (bt j) / bt j, in the            *)
(*    coordinates io of the elements of K0 killed by p                       *)
(*    (CURVE_COVER_K0_KUMMER_ONTO).                                          *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of the first, the third and    *)
(* the last of them (the comment at the lines). The text is read under       *)
(* pinned numeral priorities; the interface and the flag                     *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

let mg_cover_kummer_k0_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in a fresh load of that file. The   *)
(* two calls after it put the files of the third line that are still to be   *)
(* read into the numeral priorities of a fresh load of that line             *)
(* (FLT/curvelaplacian.ml: complex on top; the files after it: num on        *)
(* top). The last line brings FLT/mg_cover_k0_levels.ml too. The three       *)
(* lines before it name the first files that a fresh load of it reads        *)
(* beyond the lines above, and the call puts the files after them into the   *)
(* numeral priorities of that load (num on top).                             *)
type_invention_error := false;;
needs "FLT/mg_cover_kummer_trace.ml";;
prioritize_complex();;
type_invention_error := false;;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
type_invention_error := false;;
needs "FLT/complexresidues.ml";;
type_invention_error := false;;
needs "FLT/laurentfield.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_div.ml";;
type_invention_error := true;;

let mg_cover_kummer_k0_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The residue map of a covering is a ring homomorphism of the valuation     *)
(* ring that vanishes exactly on its maximal ideal.                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_HOMOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> ring_homomorphism (subring_generated k v,fb) s /\
         (!a. a IN v
              ==> (s a = ring_0 fb <=>
                   a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(el 5 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "hom")
     (LABEL_TAC "ker")))) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (v:A->bool) /\ ring_1 k IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "ker" ACCEPT_TAC] THEN
  SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` ASSUME_TAC THENL
   [KUMMER_INST_TAC "ker" [`ring_0 k:A`] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN v ==> (s:A->C) (ring_neg k x) = ring_neg fb (s x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "car" [`x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_neg k x:A = ring_sub k (ring_0 k) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `xa IN ring_carrier r
        ==> ring_neg r xa:A = ring_sub r (ring_0 r) xa`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    KUMMER_INST_TAC "hom" [`ring_0 k:A`; `x:A`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(RING_RULE
     `ya IN ring_carrier r
      ==> ring_sub r (ring_0 r) ya:C = ring_neg r ya`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
              CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* K0 with its coordinates and its radius satisfies kummer_coordinates. The  *)
(* helper specializes a statement on the covering to the variables of the    *)
(* goal, with given terms for its last variables.                            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COVER_SPEC tms th =
  let vs = fst(strip_forall(concl th)) in
  let n = length vs - length tms in
  SPECL tms (SPECL (fst(chop_list n vs)) th);;

(* Three of the theorems from here on rest on theorems of FLT/               *)
(* mg_cover_k0_levels.ml and FLT/mg_cover_div.ml. They are proved with       *)
(* a variant of prove without its test on the hypotheses of the result       *)
(* (they have none).                                                         *)

let mg_cover_kummer_k0_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_cover_kummer_k0_prove: justification gave wrong theorem";;

let CURVE_COVER_K0_KUMMER_COORDINATES = mg_cover_kummer_k0_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm z.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     z IN ring_carrier k /\ ring_order k z = p
     ==> kummer_coordinates (k,v,mm,abv) (p,z)
          (curve_pic0 (k,l) h,
           curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)))
          (t,curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts),
           curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i l)) [0; 1; 2; 3; 7; 8] THEN
    LABEL_TAC "cov" (el 4 l) THEN LABEL_TAC "gen" (el 5 l) THEN
    LABEL_TAC "crd" (el 6 l)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov" (fun th ->
    let hm = MATCH_MP CURVE_COVER_RESIDUE_HOMOMORPHISM th in
    ASSUME_TAC(CONJUNCT1 hm) THEN LABEL_TAC "ker" (CONJUNCT2 hm)) THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_K0_SUBGROUP) THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k (v:A->bool)) mm`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
      LOCAL_PLACE_SETTING) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN mm
           ==> x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))) /\
    (!x:A. x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v)) ==> x IN mm)`
  (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`;
                 `p:num`; `z:A`] QBAR_PRIME_LAMBDA_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k):A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`;
                 `fb:C ring`; `s:A->C`]
    QBAR_PRIME_LAMBDA_POW_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "m1" [`x:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    KUMMER_INST_TAC "ker" [`x:A`] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "gen" (fun gen ->
    USE_THEN "crd" (fun crd ->
      MP_TAC(MATCH_MP CURVE_COVER_K0_COORDINATE_BIJECTION
              (CONJ cov (CONJ gen crd)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1")
   (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3"))) THEN
  REWRITE_TAC[kummer_coordinates] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE];
    REWRITE_TAC[CURVE_COVER_K0_RADIUS_LT];
    MAP_EVERY X_GEN_TAC [`x:(B->bool)frag->bool`; `j:num`] THEN
    STRIP_TAC THEN USE_THEN "m2" MATCH_MP_TAC THEN
    USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun cov -> USE_THEN "crd" (fun crd ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ cov crd))));
    X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
    USE_THEN "b3" MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "m1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`; `j:num`] THEN
    STRIP_TAC THEN
    MP_TAC(KUMMER_COVER_SPEC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`]
     CURVE_COVER_K0_COORDINATE_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(KUMMER_COVER_SPEC
     [`ring_sub k z (ring_1 k):A`; `x:(B->bool)frag->bool`]
     CURVE_COVER_K0_LEVEL_SMALL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `u:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(KUMMER_COVER_SPEC
     [`ring_sub k z (ring_1 k):A`; `u:(B->bool)frag->bool`]
     CURVE_COVER_K0_TORSION_RADIUS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(KUMMER_COVER_SPEC [`ring_sub k z (ring_1 k):A`]
      CURVE_COVER_K0_TORSION_CARD) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:(B->bool)frag->bool` THEN DISCH_TAC THEN
    MP_TAC(KUMMER_COVER_SPEC
     [`ring_sub k z (ring_1 k):A`; `y:(B->bool)frag->bool`]
     CURVE_COVER_K0_DIVISIBLE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(KUMMER_COVER_SPEC
     [`ring_sub k z (ring_1 k):A`; `y:(B->bool)frag->bool`]
     CURVE_COVER_K0_SMALL_ROOT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The group of a local layer acts on K0 through automorphisms of the        *)
(* function field that keep the coordinate functions and the fibres of the   *)
(* chart: the map on divisor classes is a homomorphism of the class group,   *)
(* it keeps K0 and acts on the coordinates.                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_KUMMER_LAYER_ACTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm f gal.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     1 <= f /\
     (!ga. ga IN group_carrier (local_layer_group k mm p f)
           ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                 (t,ys,ts) (gal ga,ga)) /\
     (!ga u. ga IN group_carrier (local_layer_group k mm p f) /\
             u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) /\
             group_pow (curve_pic0 (k,l) h) u p =
             group_id (curve_pic0 (k,l) h)
             ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga))) u = u)
     ==> kummer_layer_action (k,mm) (p,f)
          (curve_pic0 (k,l) h,
           curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)))
          (t,curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts))
          (\ga. IMAGE (frag_extend (frag_of o IMAGE (gal ga))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "cov" (el 0 l) THEN LABEL_TAC "gen" (el 1 l) THEN
    LABEL_TAC "crd" (el 2 l) THEN ASSUME_TAC(el 3 l) THEN
    LABEL_TAC "aut" (el 4 l) THEN LABEL_TAC "tor" (el 5 l)) THEN
  USE_THEN "cov" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "ks" (REWRITE_RULE[SUBSET]
     (MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (MATCH_MP CURVE_COVER_K0_SUBGROUP th)))) THEN
  REWRITE_TAC[kummer_layer_action] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`sa:A->A`; `x:(B->bool)frag->bool`] THEN
    STRIP_TAC THEN KUMMER_INST_TAC "aut" [`sa:A->A`] THEN DISCH_TAC THEN
    USE_THEN "cov" (fun cov -> USE_THEN "gen" (fun gen ->
      USE_THEN "crd" (fun crd ->
        FIRST_ASSUM(fun aut -> FIRST_ASSUM(fun xk ->
          MP_TAC(MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
           (CONJ cov (CONJ gen (CONJ crd (CONJ aut xk)))))))))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`sa:A->A`; `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
  STRIP_TAC THEN KUMMER_INST_TAC "aut" [`sa:A->A`] THEN
  REWRITE_TAC[curve_cover_coordinate_automorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `(gal:(A->A)->B->B) sa`; `sa:A->A`]
   CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPECL [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "ks" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer map of K0 over the layer f is onto the unit-Kummer characters. *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_KUMMER_ONTO = mg_cover_kummer_k0_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm f gal io bt.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     1 <= f /\
     (!ga. ga IN group_carrier (local_layer_group k mm p f) ==>
         curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
         (gal ga,ga)) /\
     (!ga ga'. ga IN group_carrier (local_layer_group k mm p f) /\
             ga' IN group_carrier (local_layer_group k mm p f)
             ==> gal (ga o ga') = gal ga o gal ga') /\
     (!ga u. ga IN group_carrier (local_layer_group k mm p f) /\
            u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h)
            ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga))) (u) = u) /\
     (!u j. u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h) /\ j < t
            ==> ring_pow k (io u j) p = ring_1 k) /\
     (!u u' j. u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h) /\
               u' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u')
            p = group_id (curve_pic0 (k,l) h) /\ j < t
               ==> io (group_mul (curve_pic0 (k,l) h) u u') j = ring_mul k
                   (io u j) (io u' j)) /\
     (!c. (!j. j < t ==> c j IN ring_carrier k /\ ring_pow k (c j) p = ring_1
         k)
          ==> ?!u. u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h) /\
                   !j. j < t ==> io u j = c j) /\
     (!j. j < t
          ==> bt j IN ring_carrier k /\
              ring_unit (local_layer_ring k v mm p f) (ring_pow k (bt j) p))
     ==> ?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
             (!ga. ga IN group_carrier (local_layer_group k mm p f)
                  ==> IMAGE (frag_extend (frag_of o IMAGE (gal ga)))
                      (group_pow (curve_pic0 (k,l) h) (w) p) = group_pow
                      (curve_pic0 (k,l) h) (w) p) /\
             (!ga j. ga IN group_carrier (local_layer_group k mm p f) /\ j < t
                    ==> io (group_div (curve_pic0 (k,l) h) (IMAGE
                        (frag_extend (frag_of o IMAGE (gal ga))) (w)) w) j =
                        ring_div k (ga (bt j)) (bt j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i l)) [0; 1; 2; 3; 4; 5; 6; 7] THEN
    LABEL_TAC "aut" (el 8 l) THEN LABEL_TAC "tor" (el 10 l) THEN
    LABEL_TAC "io1" (el 11 l) THEN LABEL_TAC "io2" (el 12 l) THEN
    LABEL_TAC "io3" (el 13 l) THEN LABEL_TAC "bt" (el 14 l)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_K0_KUMMER_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_K0_KUMMER_LAYER_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `kummer_root_coordinates (k:A ring) p
     (curve_pic0 (k,l) (h:A->B),
      curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))) t io`
  ASSUME_TAC THENL
   [REWRITE_TAC[kummer_root_coordinates] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun c -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun r ->
    USE_THEN "bt" (fun b ->
      MP_TAC(MATCH_MP KUMMER_ONTO (CONJ c (CONJ a (CONJ r b)))))))) THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)frag->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:(B->bool)frag->bool` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_cover_kummer_k0_saved_interface;;
type_invention_error := mg_cover_kummer_k0_saved_tie;;
