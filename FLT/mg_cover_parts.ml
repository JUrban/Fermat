(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE PARTS OF THE TORSION.   *)
(*                                                                           *)
(* For a function field l of one variable over an algebraically closed field *)
(* k with a valuation ring v and a covering with two components              *)
(* (curve_two_component_covering, FLT/mg_cover_defs.ml), the classes of      *)
(* degree 0 of l that contain an admissible divisor (the good classes,       *)
(* curve_cover_good_class) form a subgroup of Pic0 l. This file defines, for *)
(* a natural number n, three sets of classes killed by n, and the lemmas     *)
(* that unfold them; nothing in it is special to modular curves.             *)
(*                                                                           *)
(*  curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n                 *)
(*     THE FINITE PART: the good classes killed by n. For the Jacobian of a  *)
(*     curve with semistable reduction these are the points of order         *)
(*     dividing n of the connected component of the Neron model.             *)
(*  curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n               *)
(*     THE TORIC PART, for n <> 0: the elements of the finite part that are  *)
(*     orthogonal to the whole finite part for a divisorial Weil pairing of  *)
(*     level n (curve_divisorial_weil_pairing, FLT/curveweilpair.ml: a       *)
(*     predicate on pairings; two of them agree on the classes killed by n,  *)
(*     CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE of FLT/curvetatepair.ml, so      *)
(*     "for a pairing" and "for every pairing" say the same:                 *)
(*     CURVE_COVER_TORIC_PAIRING). It is empty for n = 0.                    *)
(*  curve_cover_finpart (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) ig n          *)
(*     THE EXTENDING PART for a set ig of automorphisms of l (an inertia     *)
(*     group, acting on places by IMAGE sg and on classes by IMAGE           *)
(*     (frag_extend (frag_of o IMAGE sg)), as in FLT/curvegalois.ml):        *)
(*     the classes x killed by n such that x - y is good for some class y    *)
(*     that every element of ig fixes. It holds the finite part              *)
(*     (CURVE_COVER_FIN_SUBSET_FINPART).                                     *)
(*                                                                           *)
(* The three sets depend on the covering only through the two chart domains  *)
(* with their place maps: neither the element pv that measures the widths    *)
(* nor a group enters, so the same sets serve every base over which the      *)
(* covering is used.                                                         *)
(*                                                                           *)
(*  curve_cover_kummer_residues (k,l) h abv fb (w1,r1) (w2,r2) p lam gf      *)
(*     A condition on a function gf that is integral with residue 1 on both  *)
(*     charts, for a prime p and lam = zeta - 1 with zeta a p-th root of     *)
(*     unity other than 1: whenever (gf - 1) / c is integral on both charts  *)
(*     for a constant c of absolute value greater than that of lam^p, its    *)
(*     two residues are p-th powers in the residue curve; and if             *)
(*     (gf - 1) / lam^p is integral on both charts, its two residues have    *)
(*     the form h^p - h. It is the hypothesis under which the good classes   *)
(*     of order p with trivial specialization are counted by the jumps of    *)
(*     these h at the nodes.                                                 *)
(*                                                                           *)
(* A condition on an automorphism sg of l over an automorphism tg of k:      *)
(*  curve_cover_inertial_depth (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)     *)
(*                             (w2,r2) (dom2,pm2) m (adom,t1) (sg,tg)        *)
(*     (sg,tg) is INERTIAL: it preserves the absolute value and fixes the    *)
(*     residue map of v, the integers and residue maps of the two charts and *)
(*     their domains and place maps, it maps every annulus to itself and     *)
(*     KEEPS THE DEPTH abv (t1 e (P)) of its places. It is                   *)
(*     curve_cover_inertial of FLT/mg_cover_defs.ml with "the depth is       *)
(*     kept" in the place of "sg (t1 e) = t1 e": a condition that does not   *)
(*     depend on the choice of the annulus parameters.                       *)
(*                                                                           *)
(* The needs lines, with a constant that needs each:                         *)
(*   FLT/mg_cover_defs.ml   curve_cover_good_class                           *)
(*   FLT/curvetatepair.ml   curve_divisorial_weil_pairing (it loads          *)
(*                               FLT/curveweilpair.ml),                      *)
(*                               CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE        *)
(* The first line is read as in a fresh load of that file; the files that    *)
(* the second line still reads are then read under the numeral priorities    *)
(* of its own fresh load. The file pins the numeral priorities after its     *)
(* needs lines and restores the interface and the type invention flag at     *)
(* its end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

let mg_cover_parts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := mg_cover_parts_saved_tie;;

let mg_cover_parts_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The finite part, the toric part, the extending part.                      *)
(* ------------------------------------------------------------------------- *)

let curve_cover_fin = new_definition
 `curve_cover_fin (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (n:num) =
        {x | x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h) /\
             curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               x}`;;

let curve_cover_toric = new_definition
 `curve_cover_toric (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (n:num) =
        {u | u IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n /\
             ~(n = 0) /\
             ?e. curve_divisorial_weil_pairing (k,l) h n e /\
                 !x. x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1)
                            (dom2,pm2) n
                     ==> e u x = ring_1 k}`;;

let curve_cover_finpart = new_definition
 `curve_cover_finpart (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (ig:(B->B)->bool) (n:num) =
        {x | x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h) /\
             ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                 (!sg. sg IN ig
                       ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y) /\
                 curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) (group_div (curve_pic0 (k,l) h) x y)}`;;

(* ------------------------------------------------------------------------- *)
(* Inertial pairs in the form with the depth; coordinates fixed by a group.  *)
(* ------------------------------------------------------------------------- *)

let curve_cover_inertial_depth = new_definition
 `curve_cover_inertial_depth (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool,t1:num->B)
        (sg:B->B,tg:A->A) <=>
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
        (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
        (!a. a IN v ==> s(tg a) = s a) /\
        (!f. f IN w1 ==> sg f IN w1 /\ r1(sg f) = r1 f) /\
        (!f. f IN w2 ==> sg f IN w2 /\ r2(sg f) = r2 f) /\
        (!P. P IN dom1 ==> IMAGE sg P IN dom1 /\ pm1(IMAGE sg P) = pm1 P) /\
        (!P. P IN dom2 ==> IMAGE sg P IN dom2 /\ pm2(IMAGE sg P) = pm2 P) /\
        (!e P. e < m /\ P IN adom e
               ==> IMAGE sg P IN adom e /\
                   abv(curve_eval (k,l) h (IMAGE sg P) (t1 e)) =
                   abv(curve_eval (k,l) h P (t1 e)))`;;

(* ------------------------------------------------------------------------- *)
(* The condition on the residues of gf - 1 for a function gf with residue 1  *)
(* on both charts (see the head of the file).                                *)
(* ------------------------------------------------------------------------- *)

let curve_cover_kummer_residues = new_definition
 `curve_cover_kummer_residues (k:A ring,l:B ring) (h:A->B) (abv:A->real)
        (fb:C ring) (w1:B->bool,r1:B->C) (w2:B->bool,r2:B->C)
        (p:num) (lam:A) (gf:B) <=>
        (!c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
             abv lam pow p < abv c /\
             ring_div l (ring_sub l gf (ring_1 l)) (h c) IN w1 /\
             ring_div l (ring_sub l gf (ring_1 l)) (h c) IN w2
             ==> ?h1 h2.
                   h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
                   r1(ring_div l (ring_sub l gf (ring_1 l)) (h c)) =
                   ring_pow fb h1 p /\
                   r2(ring_div l (ring_sub l gf (ring_1 l)) (h c)) =
                   ring_pow fb h2 p) /\
        (ring_div l (ring_sub l gf (ring_1 l)) (h(ring_pow k lam p)) IN w1 /\
         ring_div l (ring_sub l gf (ring_1 l)) (h(ring_pow k lam p)) IN w2
         ==> ?h1 h2.
               h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
               r1(ring_div l (ring_sub l gf (ring_1 l))
                    (h(ring_pow k lam p))) =
               ring_sub fb (ring_pow fb h1 p) h1 /\
               r2(ring_div l (ring_sub l gf (ring_1 l))
                    (h(ring_pow k lam p))) =
               ring_sub fb (ring_pow fb h2 p) h2)`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding: membership in the three parts.                                 *)
(* ------------------------------------------------------------------------- *)

let IN_CURVE_COVER_FIN = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 n x.
        x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n <=>
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x`,
  REWRITE_TAC[curve_cover_fin; IN_ELIM_THM]);;

let IN_CURVE_COVER_TORIC = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 n u.
        u IN curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n <=>
        u IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n /\
        ~(n = 0) /\
        ?e. curve_divisorial_weil_pairing (k,l) h n e /\
            !x. x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n
                ==> e u x = ring_1 k`,
  REWRITE_TAC[curve_cover_toric; IN_ELIM_THM]);;

let IN_CURVE_COVER_FINPART = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 ig n x.
        x IN curve_cover_finpart (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               ig n <=>
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
            (!sg. sg IN ig
                  ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y) /\
            curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
              (group_div (curve_pic0 (k,l) h) x y)`,
  REWRITE_TAC[curve_cover_finpart; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The inclusions: the toric part lies in the finite part; the finite part   *)
(* lies in the extending part when the elements of ig fix the class 0; the   *)
(* toric part at the level 0 is empty.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORIC_SUBSET_FIN = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 n.
        curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n SUBSET
        curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n`,
  REWRITE_TAC[SUBSET; IN_CURVE_COVER_TORIC] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CURVE_COVER_FIN_SUBSET_FINPART = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 ig n.
        (!sg. sg IN ig
              ==> IMAGE (frag_extend (frag_of o IMAGE sg))
                        (group_id(curve_pic0 (k,l) h)) =
                  group_id(curve_pic0 (k,l) h))
        ==> curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n SUBSET
            curve_cover_finpart (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) ig n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_CURVE_COVER_FIN; IN_CURVE_COVER_FINPART] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `group_id(curve_pic0 (k:A ring,l:B ring) (h:A->B))` THEN
  ASM_REWRITE_TAC[GROUP_ID; group_div; GROUP_INV_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The toric part by any pairing of the level.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TORIC_PAIRING = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 n e u.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e
        ==> (u IN curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    n <=>
             u IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n /\
             !x. x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                        n
                 ==> e u x = ring_1 k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_CURVE_COVER_TORIC] THEN
  ASM_CASES_TAC
   `(u:(B->bool)frag->bool) IN
    curve_cover_fin (k:A ring,l:B ring) (h:A->B) v (fb:C ring,s)
      (dom1,pm1) (dom2,pm2) n` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN
     `e0:((B->bool)frag->bool)->((B->bool)frag->bool)->A`
     STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CURVE_COVER_FIN]) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    EXISTS_TAC `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_parts_saved_interface;;
type_invention_error := mg_cover_parts_saved_tie;;
