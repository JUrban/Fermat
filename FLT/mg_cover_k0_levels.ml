(* ========================================================================= *)
(* THE KERNEL K0 OF THE SPECIALIZATION AT GENUS 0: the group law in the      *)
(* coordinates, multiplication by p on the levels, the p-torsion.            *)
(*                                                                           *)
(* Setting: a covering with two components whose residue curve has genus 0,  *)
(* with a coordinate datum (t,ys,ts) (FLT/mg_cover_k0.ml): every x in        *)
(* K0 is the class of E_x - E0 for one divisor E_x with one place in each    *)
(* fibre D_j over ys j, d_j(x) is the value of ts j at that place, and       *)
(* rho(x) the largest abv (d_j(x)).                                          *)
(*                                                                           *)
(* Method. A principal divisor supported on the fibres D_j, of degree 0 on   *)
(* each of them, is the divisor of a function f that is 1 on both residue    *)
(* curves and at a place of the first annulus. If f is not 1 then f = 1 +    *)
(* c eps with 0 < abv c < 1 and eps integral on both charts; the residue of  *)
(* eps on the second chart is a constant c2, the residue e1 on the first     *)
(* chart is regular off the ys j, takes the value c2 at every node, and has  *)
(* a pole of order at least 2 at some ys j (a function with at most simple   *)
(* poles at the ys j is determined by its values at the nodes). On each      *)
(* fibre the polar part of e1 is read off from the divisor of f              *)
(* (FLT/mg_cover_fibre_local.ml).                                            *)
(*                                                                           *)
(* The main theorems: CURVE_COVER_K0_COORDINATE_ADD and _RADIUS_MUL (the     *)
(* group law in the coordinates up to products), CURVE_COVER_K0_LEVEL_BOUND, *)
(* _LEVEL_SMALL, _LEVEL_LARGE, _LEVEL_ONE (multiplication by p for a prime   *)
(* p with abv p < 1, against lam with abv lam^(p-1) = abv p), and            *)
(* CURVE_COVER_K0_TORSION_RADIUS, _TORSION_CARD_LE, _TORSION_FIXED (the      *)
(* elements with p-th power 1: radius abv lam, at most p^t of them, fixed by *)
(* the automorphisms that are trivial on the residues and fix lam).          *)
(*                                                                           *)
(* The needs lines are read as in a fresh load of those files. The text is   *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 45 theorems of this file are kept.  *)

let mg_cover_k0_levels_saved_tie = !type_invention_error;;
(* The needs lines are read as in a fresh load of those files.               *)
type_invention_error := false;;
needs "FLT/mg_cover_fibre_local.ml";;
needs "FLT/mg_cover_k0_genus0.ml";;
type_invention_error := true;;

let mg_cover_k0_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. DIVISORS ON THE FIBRES AND THEIR CLASSES.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The n-th power of the class of d is the class of n d.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_COSET_POW = prove
 (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d) n =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_cmul (&n) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl dg dd" THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[group_pow;
      FRAG_MODULE `frag_cmul (&0) (d:(B->bool)frag) = frag_0`] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_COSET_0 THEN
    USE_THEN "fl" ACCEPT_TAC;
    REWRITE_TAC[group_pow] THEN POP_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
      `frag_cmul (&n) (d:(B->bool)frag)`] CURVE_PIC0_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC FREE_ABELIAN_GROUP_CMUL THEN USE_THEN "dg" ACCEPT_TAC;
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
        USE_THEN "dd" SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RZERO]];
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN CONV_TAC FRAG_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* A divisor with one place pl j in each fibre D_j: it is good, its          *)
(* reductions are the sum of the ys j and 0, its degree is t, and it has the *)
(* multiplicity 1 at pl j, 0 at the other places.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_FAMILY = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts pl d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t ==> pl j IN dom1 /\ pm1 (pl j) = ys j) /\
     iterate frag_add {j | j < t} (\j. frag_of (pl j)) = d
     ==> d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
         curve_cover_good_divisor (dom1,dom2) d /\
         curve_chart_reduction (dom1,pm1) d =
         iterate frag_add (IMAGE ys {j | j < t}) frag_of /\
         curve_chart_reduction (dom2,pm2) d = frag_0 /\
         curve_divisor_degree (k,l) h d = &t /\
         (!j P. j < t /\ P IN dom1 /\ pm1 P = ys j
                ==> dest_frag d P = if P = pl j then &1 else &0) /\
         (!P. ~(?j. j < t /\ P IN dom1 /\ pm1 P = ys j)
              ==> dest_frag d P = &0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat plf ddef" THEN
  USE_THEN "dat" (fun th ->
    LABEL_TAC "yinj" (el 1 (CONJUNCTS
      (GEN_REWRITE_RULE I [curve_cover_coordinates] th)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "yinj" (fun yi -> USE_THEN "plf" (fun pf ->
   USE_THEN "ddef" (fun dd ->
    let ths = CONJUNCTS(REWRITE_RULE[dd]
      (MATCH_MP CURVE_COVER_FIBRE_DIVISOR_FACTS (CONJ c (CONJ yi pf)))) in
    LABEL_TAC "df" (el 1 ths) THEN
    REWRITE_TAC[el 0 ths; el 2 ths; el 3 ths; el 4 ths; el 5 ths])))) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl")
     (CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "pp"))) THEN
    USE_THEN "df" (fun th -> REWRITE_TAC[th]) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "pe")
       (LABEL_TAC "il"))) THEN
      USE_THEN "pe" SUBST1_TAC THEN AP_TERM_TAC THEN
      USE_THEN "yinj" MATCH_MP_TAC THEN
      USE_THEN "il" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "il" (fun il -> USE_THEN "plf" (fun pf ->
        REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP pf il))])) THEN
      USE_THEN "pe" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "pp" ACCEPT_TAC;
      DISCH_TAC THEN EXISTS_TAC `j:num` THEN
      USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "nf") THEN
    USE_THEN "df" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    POP_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "pe")
     (LABEL_TAC "il"))) THEN
    USE_THEN "nf" MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `i:num` THEN
    USE_THEN "il" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pe" SUBST1_TAC THEN
    USE_THEN "il" (fun il -> USE_THEN "plf" (fun pf ->
      ACCEPT_TAC(MATCH_MP pf il)))]);;

(* ========================================================================= *)
(* 2. THE NORMAL FORM OF A PRINCIPAL DIVISOR ON THE FIBRES.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The normal form. A principal divisor dg supported on the fibres over the  *)
(* ys j, with both reductions 0, is the divisor of a function gf that is 1,  *)
(* or of the form 1 + c eps with c a nonzero non-unit of v and eps integral  *)
(* on the first chart, where the residue e1 of eps is regular off the ys j,  *)
(* takes one constant value c2 at all the nodes, and has a pole of order at  *)
(* least 2 at some ys j (u j e1 is not regular at ys j).                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_NORMAL_FORM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts dg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_good_divisor (dom1,dom2) dg /\
     curve_chart_reduction (dom1,pm1) dg = frag_0 /\
     curve_chart_reduction (dom2,pm2) dg = frag_0 /\
     dg IN curve_principal_divisors (k,l) h /\
     (!P. ~(?j. j < t /\ P IN dom1 /\ pm1 P = ys j) ==> dest_frag dg P = &0)
     ==> ?gf. (!P. curve_place (k,l) h P
                   ==> curve_ord l P gf = dest_frag dg P) /\
              (gf = ring_1 l \/
               ?c eps c2.
                  c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
                  eps IN w1 /\
                  gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
                  (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I
                         y /\
                       ~(y IN IMAGE ys {j | j < t})
                       ==> &0 <= curve_ord fb y (r1 eps)) /\
                  c2 IN IMAGE s v /\
                  (!e. e < m
                       ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs e) (r1 eps) = c2) /\
                  ?j. j < t /\
                      ~(ring_mul fb (r1 (ts j)) (r1 eps) IN ys j))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat good rd1 rd2 prin supp" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "vs" (el 4 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["hpd",3; "deg1",4; "rp1",5; "rp2",6; "ffb",7; "feb",8; "degb",12]) THEN
  USE_THEN "rp1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc1" (el 0 ths) THEN LABEL_TAC "rc1" (el 3 ths)) THEN
  USE_THEN "rp2" (fun rp ->
    LABEL_TAC "rc2" (el 3 (CONJUNCTS
      (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "ch1" c1 THEN LABEL_TAC "ch2" c2 THEN
    LABEL_TAC "dp1" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "dp2" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2))) THEN
    LABEL_TAC "np2" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "m0" (el 0 ths) THEN LABEL_TAC "n1e" (el 1 ths) THEN
    LABEL_TAC "n2e" (el 2 ths) THEN LABEL_TAC "xin" (el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "anp"
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th) THEN
    LABEL_TAC "gan"
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS th) THEN
    LABEL_TAC "nv" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES th) THEN
    LABEL_TAC "ne" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL th) THEN
    LABEL_TAC "rconst" (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th) THEN
    LABEL_TAC "disj" (MATCH_MP CURVE_COVER_CHART_DOMAINS_DISJOINT th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "good" (fun g -> USE_THEN "rd1" (fun a ->
   USE_THEN "rd2" (fun b -> USE_THEN "prin" (fun p ->
    MP_TAC(MATCH_MP CURVE_COVER_NORMAL_FORM
      (CONJ c (CONJ g (CONJ a (CONJ b p)))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (X_CHOOSE_THEN `R:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2 (LABEL_TAC "g2")
    (CONJUNCTS_THEN2 (LABEL_TAC "gz") (CONJUNCTS_THEN2 (LABEL_TAC "rg1")
     (CONJUNCTS_THEN2 (LABEL_TAC "rg2") (CONJUNCTS_THEN2 (LABEL_TAC "og")
      (CONJUNCTS_THEN2 (LABEL_TAC "ra") (CONJUNCTS_THEN2 (LABEL_TAC "gr")
       (LABEL_TAC "ev"))))))))))) THEN
  EXISTS_TAC `gf:B` THEN USE_THEN "og" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `gf = ring_1 (l:B ring)` THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "gn") THEN DISJ2_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `gf:B`]
   REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `ce:A`
   (X_CHOOSE_THEN `eps:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
     (CONJUNCTS_THEN2 (LABEL_TAC "cni") (CONJUNCTS_THEN2 (LABEL_TAC "cek")
      (CONJUNCTS_THEN2 (LABEL_TAC "edef") (CONJUNCTS_THEN2 (LABEL_TAC "ew1")
       (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (CONJUNCTS_THEN2 (LABEL_TAC "geq")
        (LABEL_TAC "nz")))))))))))) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ dest_frag dg P = &0
        ==> (eps:B) IN P /\ &0 <= curve_ord l P eps`
   (LABEL_TAC "pe") THENL
   [X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pp") (LABEL_TAC "dz")) THEN
    SUBGOAL_THEN `(gf:B) IN P` (LABEL_TAC "gp") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "pp" (fun pp -> USE_THEN "og" (fun og ->
        REWRITE_TAC[pp; MATCH_MP og pp])) THEN
      USE_THEN "dz" (fun th -> REWRITE_TAC[th; INT_LE_REFL]) THEN
      USE_THEN "wc1" MATCH_MP_TAC THEN USE_THEN "g1" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(eps:B) IN P` (LABEL_TAC "ep") THENL
     [USE_THEN "edef" SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `ce:A`]
       CURVE_PLACE_SCALED_DIFFERENCE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "deg1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    USE_THEN "ep" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `eps:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> &0 <= curve_ord l P (eps:B)`
   (LABEL_TAC "ann") THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN
    DISCH_THEN(fun lp -> USE_THEN "anp" (fun anp -> USE_THEN "gan"
     (fun gan -> USE_THEN "good" (fun gd -> USE_THEN "pe" (fun pe ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP pe
       (CONJ (CONJUNCT1(MATCH_MP anp lp))
             (MATCH_MP gan (CONJ gd lp))))))))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom2 ==> &0 <= curve_ord l P (eps:B)`
   (LABEL_TAC "ed2") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pd") THEN
    USE_THEN "pe" (MATCH_MP_TAC o MATCH_MP (TAUT
     `(a ==> b /\ c) ==> a ==> c`) o SPEC `P:B->bool`) THEN
    CONJ_TAC THENL
     [USE_THEN "dp2" MATCH_MP_TAC THEN USE_THEN "pd" ACCEPT_TAC;
      USE_THEN "supp" MATCH_MP_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (fun th ->
        USE_THEN "disj" (fun dj -> MP_TAC(MATCH_MP dj
          (CONJUNCT1(CONJUNCT2 th)))))) THEN
      USE_THEN "pd" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom1 /\ ~((pm1:(B->bool)->(C->bool)) P IN IMAGE ys {j | j < t})
        ==> &0 <= curve_ord l P (eps:B)`
   (LABEL_TAC "ed1") THENL
   [X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "pn")) THEN
    USE_THEN "pe" (MATCH_MP_TAC o MATCH_MP (TAUT
     `(a ==> b /\ c) ==> a ==> c`) o SPEC `P:B->bool`) THEN
    CONJ_TAC THENL
     [USE_THEN "dp1" MATCH_MP_TAC THEN USE_THEN "pd" ACCEPT_TAC;
      USE_THEN "supp" MATCH_MP_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (fun th ->
        USE_THEN "pn" MP_TAC THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `j:num` THEN
        REWRITE_TAC[CONJUNCT1 th; CONJUNCT2(CONJUNCT2 th)]))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((xt:num->C->bool) e) /\
            (~((r1:B->C) eps = ring_0 fb)
             ==> &0 <= curve_ord fb ((xs:num->C->bool) e) (r1 eps)) /\
            (~((r2:B->C) eps = ring_0 fb)
             ==> &0 <= curve_ord fb (xt e) (r2 eps)) /\
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e)
              (r1 eps) =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (xt e)
              (r2 eps)`
   (LABEL_TAC "nd") THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "xin" (fun xin -> USE_THEN "np2"
     (fun np -> REWRITE_TAC[MATCH_MP np (CONJUNCT2(MATCH_MP xin le))]))) THEN
    USE_THEN "nv" (MP_TAC o SPECL [`e:num`; `eps:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
     (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
       (X_CHOOSE_THEN `a:A` (fun th ->
          REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th));
                      GSYM(CONJUNCT2(CONJUNCT2 th))]))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> &0 <= curve_ord fb y ((r2:B->C) eps)`
   (LABEL_TAC "e2reg") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_THEN(LABEL_TAC "py") THEN
    ASM_CASES_TAC `(r2:B->C) eps = ring_0 fb` THENL
     [POP_ASSUM SUBST1_TAC THEN REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "n2") THEN
    ASM_CASES_TAC `(y:C->bool) IN nodes2` THENL
     [FIRST_ASSUM(fun th -> USE_THEN "n2e" (fun ne ->
        X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 (LABEL_TAC "le")
          (SUBST1_TAC o SYM)) (MATCH_MP ne th))) THEN
      USE_THEN "le" (fun le -> USE_THEN "nd" (fun nd -> USE_THEN "n2"
       (fun n2 -> ACCEPT_TAC(MATCH_MP
          (el 2 (CONJUNCTS(MATCH_MP nd le))) n2))));
      POP_ASSUM(LABEL_TAC "yn") THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`; `eps:B`;
        `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_THEN(fun th ->
        USE_THEN "ed2" (fun ed -> ACCEPT_TAC(MATCH_MP ed (CONJUNCT1 th))))];
    ALL_TAC] THEN
  USE_THEN "ew2" (fun ew -> USE_THEN "rc2" (fun rc ->
    LABEL_TAC "e2c" (MATCH_MP rc ew))) THEN
  USE_THEN "e2c" (fun ec -> USE_THEN "e2reg" (fun er -> USE_THEN "rconst"
   (fun rcn -> let th = MATCH_MP rcn (CONJ ec er) in
      LABEL_TAC "c2k" (CONJUNCT1 th) THEN
      LABEL_TAC "c2e" (CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((xs:num->C->bool) e) ((r1:B->C) eps) = (r2:B->C) eps`
   (LABEL_TAC "e1node") THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(fun le -> USE_THEN "nd" (fun nd ->
      let cs = CONJUNCTS(MATCH_MP nd le) in
      REWRITE_TAC[el 3 cs] THEN
      USE_THEN "c2e" (fun ce -> ACCEPT_TAC(MATCH_MP ce (el 0 cs)))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
        ~(y IN IMAGE (ys:num->C->bool) {j | j < t})
        ==> &0 <= curve_ord fb y ((r1:B->C) eps)`
   (LABEL_TAC "e1reg") THENL
   [X_GEN_TAC `y:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (LABEL_TAC "yy")) THEN
    ASM_CASES_TAC `(r1:B->C) eps = ring_0 fb` THENL
     [POP_ASSUM SUBST1_TAC THEN REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "n1") THEN
    ASM_CASES_TAC `(y:C->bool) IN nodes1` THENL
     [FIRST_ASSUM(fun th -> USE_THEN "n1e" (fun ne ->
        X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 (LABEL_TAC "le")
          (SUBST1_TAC o SYM)) (MATCH_MP ne th))) THEN
      USE_THEN "le" (fun le -> USE_THEN "nd" (fun nd -> USE_THEN "n1"
       (fun n1 -> ACCEPT_TAC(MATCH_MP
          (el 1 (CONJUNCTS(MATCH_MP nd le))) n1))));
      POP_ASSUM(LABEL_TAC "yn") THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `eps:B`;
        `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `P:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "pm")) THEN
      USE_THEN "ed1" MATCH_MP_TAC THEN
      USE_THEN "pd" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pm" SUBST1_TAC THEN USE_THEN "yy" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `eps:B`; `(r2:B->C) eps`] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "simp" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`]) THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "yf" (el 11 (CONJUNCTS(MATCH_MP
      CURVE_COVER_DATUM_RESIDUE_FACTS (CONJ c a)))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let hyp = CONJ c (CONJ a d) in
    let ls = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS hyp)
    and ns = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_NODE_VALUE_FACTS hyp) in
    LABEL_TAC "vord" (el 5 ls) THEN
    LABEL_TAC "kwv" (el 0 ns) THEN LABEL_TAC "vsb" (el 1 ns) THEN
    LABEL_TAC "esub" (el 4 ns) THEN LABEL_TAC "ecst" (el 5 ns) THEN
    LABEL_TAC "ez" (MATCH_MP CURVE_COVER_DATUM_NODE_VALUES_EQ_0 hyp)))) THEN
  USE_THEN "ew1" (fun ew -> USE_THEN "rc1" (fun rc ->
    LABEL_TAC "e1c" (MATCH_MP rc ew))) THEN
  SUBGOAL_THEN `(r1:B->C) eps IN vsp` (LABEL_TAC "e1v") THENL
   [USE_THEN "vord" MATCH_MP_TAC THEN
    USE_THEN "e1c" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
    ASM_CASES_TAC
     `(w:C->bool) IN IMAGE (ys:num->C->bool) {j | j < t}` THENL
     [ALL_TAC;
      FIRST_ASSUM(fun nw -> USE_THEN "pw" (fun pw -> USE_THEN "e1reg"
       (fun er -> MP_TAC(MATCH_MP er (CONJ pw nw)) THEN
                  REWRITE_TAC[nw]))) THEN
      INT_ARITH_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    POP_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
     (LABEL_TAC "jl"))) THEN
    ASM_CASES_TAC `(r1:B->C) eps = ring_0 fb` THENL
     [POP_ASSUM SUBST1_TAC THEN REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "n1") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      let cs = CONJUNCTS(MATCH_MP yf jl) in
      LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "uc" (el 3 cs) THEN
      LABEL_TAC "uo" (el 4 cs))) THEN
    SUBGOAL_THEN `~((r1:B->C) (ts (j:num)) = ring_0 fb)`
     (LABEL_TAC "un") THENL
     [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
        REWRITE_TAC[th; CURVE_ORD_0]) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`;
      `ring_mul fb ((r1:B->C) (ts (j:num))) (r1 (eps:B))`]
     CURVE_PLACE_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "simp" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`; `(r1:B->C) eps`]
     CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "uo" SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(r1:B->C) eps = (r2:B->C) eps` (LABEL_TAC "e12") THENL
   [USE_THEN "e1c" (fun a -> USE_THEN "e2c" (fun b ->
      REWRITE_TAC[GSYM(MATCH_MP RING_SUB_EQ_0 (CONJ a b))])) THEN
    USE_THEN "ez" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "vsb" MATCH_MP_TAC THEN
      USE_THEN "e1v" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "kwv" MATCH_MP_TAC THEN USE_THEN "c2k" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "e1v" (fun a -> USE_THEN "c2k" (fun ck ->
     USE_THEN "kwv" (fun kw -> USE_THEN "esub" (fun es ->
      REWRITE_TAC[MATCH_MP es (CONJ le (CONJ a (MATCH_MP kw ck)))]))))) THEN
    USE_THEN "le" (fun le -> USE_THEN "e1node" (fun en ->
      REWRITE_TAC[MATCH_MP en le])) THEN
    USE_THEN "le" (fun le -> USE_THEN "c2k" (fun ck -> USE_THEN "ecst"
     (fun ec -> REWRITE_TAC[MATCH_MP ec (CONJ le ck)]))) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "e2c" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1:B->C) eps = ring_0 fb) /\ ~((r2:B->C) eps = ring_0 fb)`
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THENL
   [USE_THEN "nz" MP_TAC THEN USE_THEN "e12" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "ne" (MP_TAC o SPECL [`0`; `eps:B`; `R:B->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R eps = ring_0 k` SUBST1_TAC THENL
   [USE_THEN "edef" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `gf:B`; `ce:A`]
     CURVE_PLACE_SCALED_DIFFERENCE) THEN
    ANTS_TAC THENL
     [USE_THEN "m0" (fun m0 -> USE_THEN "ra" (fun ra -> USE_THEN "anp"
       (fun anp -> ASSUME_TAC(CONJUNCT1(MATCH_MP anp (CONJ m0 ra)))))) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "deg1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> USE_THEN "ev" (fun ev ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2 th) ev)))];
    ALL_TAC] THEN
  USE_THEN "m0" (fun m0 -> USE_THEN "e1node" (fun en ->
    REWRITE_TAC[MATCH_MP en m0])) THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC[REWRITE_RULE[RING_OF_NUM_0]
    (SPEC `0` (MATCH_MP CURVE_COVER_RESIDUE_OF_NUM th))]) THEN
  DISCH_THEN(fun th -> USE_THEN "n2" MP_TAC THEN REWRITE_TAC[GSYM th]));;

(* ========================================================================= *)
(* 3. THE GROUP LAW IN THE COORDINATES.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The unit ball v of an absolute value: x / c in v gives abv x <= abv c,    *)
(* and x / c a unit of v gives abv x = abv c.                                *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_DIV = prove
 (`!(k:A ring) v abv x c.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        x IN ring_carrier k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        ring_div k x c IN v
        ==> abv x <= abv c /\
            (~(ring_div k x c = ring_0 k) /\ ring_inv k (ring_div k x c) IN v
             ==> abv x = abv c)`,
  let lemma1 = prove
   (`!a b. &0 < b /\ a / b <= &1 ==> a <= b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `a = a / b * b` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE])
  and lemma2 = prove
   (`!q. &0 < q /\ inv q <= &1 ==> &1 <= q`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:real`; `inv q:real`; `&1`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                 REAL_MUL_RID])
  and lemma3 = prove
   (`!a b. &0 < b /\ a / b = &1 ==> a = b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `a = a / b * b` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID]) in
  REPEAT GEN_TAC THEN INTRO_TAC "fk av ub xk ck cn qv" THEN
  USE_THEN "xk" (fun xk -> USE_THEN "ck" (fun ck ->
    LABEL_TAC "qk" (MATCH_MP RING_DIV (CONJ xk ck)))) THEN
  USE_THEN "av" (fun av -> USE_THEN "ck" (fun ck -> USE_THEN "cn" (fun cn ->
    LABEL_TAC "cp" (MATCH_MP ABSOLUTE_VALUE_POS_LT
      (CONJ av (CONJ ck cn)))))) THEN
  USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "xk" (fun xk ->
   USE_THEN "ck" (fun ck ->
    LABEL_TAC "qa" (MATCH_MP ABSOLUTE_VALUE_DIV
      (CONJ fk (CONJ av (CONJ xk ck)))))))) THEN
  USE_THEN "qk" (fun qk -> USE_THEN "ub" (fun ub -> USE_THEN "qv" (fun qv ->
    LABEL_TAC "q1" (EQ_MP (MATCH_MP ub qk) qv)))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC lemma1 THEN USE_THEN "cp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qa" (SUBST1_TAC o SYM) THEN USE_THEN "q1" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qn") (LABEL_TAC "qi")) THEN
  MATCH_MP_TAC lemma3 THEN USE_THEN "cp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "qa" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &1 <= x ==> x = &1`) THEN
  USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC lemma2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "qk" (fun qk ->
      REWRITE_TAC[GSYM(MATCH_MP ABSOLUTE_VALUE_INV
        (CONJ fk (CONJ av qk)))]))) THEN
    USE_THEN "qk" (fun qk -> USE_THEN "ub" (fun ub ->
      REWRITE_TAC[GSYM(MATCH_MP ub (MATCH_MP RING_INV qk))])) THEN
    USE_THEN "qi" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* In a field with a subring y: if u in y is not 0 and u (rg + a / u +       *)
(* b / u^n) does not lie in y, with rg and a in y, then b is not 0.          *)
(* ------------------------------------------------------------------------- *)

let FIELD_POLAR_PART_TOP_NONZERO = prove
 (`!(fb:C ring) y u rg a b n.
        field fb /\ y subring_of fb /\ u IN y /\ ~(u = ring_0 fb) /\
        rg IN y /\ a IN y /\ b IN ring_carrier fb /\
        ~(ring_mul fb u
           (ring_add fb rg
             (ring_add fb (ring_mul fb a (ring_inv fb u))
                (ring_mul fb b (ring_pow fb (ring_inv fb u) n)))) IN y)
        ==> ~(b = ring_0 fb)`,
  let lemma = prove
   (`!(r:C ring) u ui rg a x.
        u IN ring_carrier r /\ ui IN ring_carrier r /\
        rg IN ring_carrier r /\ a IN ring_carrier r /\
        x IN ring_carrier r /\ ring_mul r u ui = ring_1 r
        ==> ring_mul r u
             (ring_add r rg
               (ring_add r (ring_mul r a ui) (ring_mul r (ring_0 r) x))) =
            ring_add r (ring_mul r u rg) a`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "ffb sub uy un rgy ay bc npole" THEN
  DISCH_THEN(LABEL_TAC "b0") THEN USE_THEN "npole" MP_TAC THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN USE_THEN "b0" SUBST1_TAC THEN
  USE_THEN "sub" (fun th -> LABEL_TAC "yc"
    (GEN_REWRITE_RULE I [SUBSET] (MATCH_MP SUBRING_OF_IMP_SUBSET th))) THEN
  USE_THEN "uy" (fun th -> USE_THEN "yc" (fun yc ->
    LABEL_TAC "uc" (MATCH_MP yc th))) THEN
  USE_THEN "rgy" (fun th -> USE_THEN "yc" (fun yc ->
    LABEL_TAC "rgc" (MATCH_MP yc th))) THEN
  USE_THEN "ay" (fun th -> USE_THEN "yc" (fun yc ->
    LABEL_TAC "ac" (MATCH_MP yc th))) THEN
  MP_TAC(ISPECL
   [`fb:C ring`; `u:C`; `ring_inv fb u:C`; `rg:C`; `a:C`;
    `ring_pow fb (ring_inv fb u:C) n`] lemma) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_INV THEN USE_THEN "uc" ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_INV THEN
      USE_THEN "uc" ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN
  USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ay" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A combination n1 d1 + n2 d2 - n3 d3 - n4 d4 of four divisors with one     *)
(* place in each fibre, n1 + n2 = n3 + n4: it is good, both reductions are   *)
(* 0, it is supported on the fibres, and its multiplicities on the fibre     *)
(* over ys j are read off from the four places.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_COMBINATION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts
    pl1 pl2 pl3 pl4 d1 d2 d3 d4 n1 n2 n3 n4.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t ==> pl1 j IN dom1 /\ pm1 (pl1 j) = ys j) /\
     iterate frag_add {j | j < t} (\j. frag_of (pl1 j)) = d1 /\
     (!j. j < t ==> pl2 j IN dom1 /\ pm1 (pl2 j) = ys j) /\
     iterate frag_add {j | j < t} (\j. frag_of (pl2 j)) = d2 /\
     (!j. j < t ==> pl3 j IN dom1 /\ pm1 (pl3 j) = ys j) /\
     iterate frag_add {j | j < t} (\j. frag_of (pl3 j)) = d3 /\
     (!j. j < t ==> pl4 j IN dom1 /\ pm1 (pl4 j) = ys j) /\
     iterate frag_add {j | j < t} (\j. frag_of (pl4 j)) = d4 /\
     n1 + n2:int = n3 + n4
     ==> curve_cover_good_divisor (dom1,dom2)
           (frag_sub (frag_add (frag_cmul n1 d1) (frag_cmul n2 d2))
                     (frag_add (frag_cmul n3 d3) (frag_cmul n4 d4))) /\
         curve_chart_reduction (dom1,pm1)
           (frag_sub (frag_add (frag_cmul n1 d1) (frag_cmul n2 d2))
                     (frag_add (frag_cmul n3 d3) (frag_cmul n4 d4))) =
         frag_0 /\
         curve_chart_reduction (dom2,pm2)
           (frag_sub (frag_add (frag_cmul n1 d1) (frag_cmul n2 d2))
                     (frag_add (frag_cmul n3 d3) (frag_cmul n4 d4))) =
         frag_0 /\
         (!P. ~(?j. j < t /\ P IN dom1 /\ pm1 P = ys j)
              ==> dest_frag
                    (frag_sub (frag_add (frag_cmul n1 d1) (frag_cmul n2 d2))
                              (frag_add (frag_cmul n3 d3) (frag_cmul n4 d4)))
                    P = &0) /\
         (!j P. j < t /\ P IN dom1 /\ pm1 P = ys j
                ==> dest_frag
                      (frag_sub (frag_add (frag_cmul n1 d1) (frag_cmul n2 d2))
                                (frag_add (frag_cmul n3 d3)
                                          (frag_cmul n4 d4))) P =
                    (n1 * (if P = pl1 j then &1 else &0) +
                     n2 * (if P = pl2 j then &1 else &0)) -
                    (n3 * (if P = pl3 j then &1 else &0) +
                     n4 * (if P = pl4 j then &1 else &0)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat p1 e1 p2 e2 p3 e3 p4 e4 nn" THEN
  MAP_EVERY (fun (pn,en,sfx) ->
    USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN pn (fun p ->
     USE_THEN en (fun e ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_FAMILY
                 (CONJ c (CONJ a (CONJ p e)))) in
      LABEL_TAC ("gd"^sfx) (el 1 ths) THEN LABEL_TAC ("ra"^sfx) (el 2 ths) THEN
      LABEL_TAC ("rb"^sfx) (el 3 ths) THEN LABEL_TAC ("df"^sfx) (el 5 ths) THEN
      LABEL_TAC ("do"^sfx) (el 6 ths))))))
   ["p1","e1","1"; "p2","e2","2"; "p3","e3","3"; "p4","e4","4"] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_ADD;
                CURVE_CHART_REDUCTION_CMUL] THEN
    MAP_EVERY (fun n -> USE_THEN n (fun th -> REWRITE_TAC[th]))
     ["ra1"; "ra2"; "ra3"; "ra4"] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (frag_add (frag_cmul n1 (z:(C->bool)frag)) (frag_cmul n2 z))
               (frag_add (frag_cmul n3 z) (frag_cmul n4 z)) =
      frag_cmul ((n1 + n2) - (n3 + n4)) z`] THEN
    USE_THEN "nn" SUBST1_TAC THEN REWRITE_TAC[INT_SUB_REFL] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_ADD;
                CURVE_CHART_REDUCTION_CMUL] THEN
    MAP_EVERY (fun n -> USE_THEN n (fun th -> REWRITE_TAC[th]))
     ["rb1"; "rb2"; "rb3"; "rb4"] THEN
    CONV_TAC FRAG_MODULE;
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "nf") THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
    MAP_EVERY (fun n -> USE_THEN "nf" (fun nf -> USE_THEN n (fun th ->
      REWRITE_TAC[MATCH_MP th nf]))) ["do1"; "do2"; "do3"; "do4"] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_SUB_REFL];
    MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`] THEN
    DISCH_THEN(LABEL_TAC "jp") THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
    MAP_EVERY (fun n -> USE_THEN "jp" (fun jp -> USE_THEN n (fun th ->
      REWRITE_TAC[MATCH_MP th jp]))) ["df1"; "df2"; "df3"; "df4"]]);;

(* ------------------------------------------------------------------------- *)
(* The normal form for a principal combination of four point divisors (the   *)
(* divisors with the places of coordinates c1 j, .., c4 j in the fibres):    *)
(* the function gf, its orders on the fibres, and the alternative gf = 1 or  *)
(* gf = 1 + c eps with a pole of the residue of eps.                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_POINT_COMBINATION_NORMAL_FORM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts
    c1 c2 c3 c4 n1 n2 n3 n4.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t
          ==> c1 j IN v /\ (c1 j = ring_0 k \/ ~(ring_inv k (c1 j) IN v))) /\
     (!j. j < t
          ==> c2 j IN v /\ (c2 j = ring_0 k \/ ~(ring_inv k (c2 j) IN v))) /\
     (!j. j < t
          ==> c3 j IN v /\ (c3 j = ring_0 k \/ ~(ring_inv k (c3 j) IN v))) /\
     (!j. j < t
          ==> c4 j IN v /\ (c4 j = ring_0 k \/ ~(ring_inv k (c4 j) IN v))) /\
     n1 + n2:int = n3 + n4 /\
     frag_sub
      (frag_add
        (frag_cmul n1
          (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c1))
        (frag_cmul n2
          (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c2)))
      (frag_add
        (frag_cmul n3
          (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c3))
        (frag_cmul n4
          (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c4)))
     IN curve_principal_divisors (k,l) h
     ==> ?gf.
          (!j P. j < t /\ P IN dom1 /\ pm1 P = ys j
                 ==> curve_ord l P gf =
                     (n1 * (if P = curve_chart_point (k,l) h (dom1,pm1)
                                     (ys j) (ts j) (c1 j)
                            then &1 else &0) +
                      n2 * (if P = curve_chart_point (k,l) h (dom1,pm1)
                                     (ys j) (ts j) (c2 j)
                            then &1 else &0)) -
                     (n3 * (if P = curve_chart_point (k,l) h (dom1,pm1)
                                     (ys j) (ts j) (c3 j)
                            then &1 else &0) +
                      n4 * (if P = curve_chart_point (k,l) h (dom1,pm1)
                                     (ys j) (ts j) (c4 j)
                            then &1 else &0))) /\
          (gf = ring_1 l \/
           ?c eps c2.
              c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
              eps IN w1 /\
              gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
              (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                   ~(y IN IMAGE ys {j | j < t})
                   ==> &0 <= curve_ord fb y (r1 eps)) /\
              c2 IN IMAGE s v /\
              (!e. e < m
                   ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                         I (xs e) (r1 eps) = c2) /\
              ?j. j < t /\ ~(ring_mul fb (r1 (ts j)) (r1 eps) IN ys j))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat v1 v2 v3 v4 nn prin" THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "cp"
    (CONJUNCT1(MATCH_MP CURVE_COVER_COORDINATES_POINT th))) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "dp1" (el 1 (CONJUNCTS
    (MATCH_MP COMPONENT_CHART_IMP
      (CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th)))))) THEN
  SUBGOAL_THEN
   `!(cv:num->A).
        (!j. j < t
             ==> cv j IN v /\ (cv j = ring_0 k \/ ~(ring_inv k (cv j) IN v)))
        ==> (!j. j < t
                 ==> curve_chart_point (k,l) (h:A->B) (dom1,pm1)
                       ((ys:num->C->bool) j) (ts j) (cv j) IN dom1 /\
                     pm1 (curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j)
                           (cv j)) = ys j)`
   (LABEL_TAC "pts") THENL
   [X_GEN_TAC `cv:num->A` THEN DISCH_THEN(LABEL_TAC "cvv") THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "cvv" (fun cvv -> USE_THEN "cp"
     (fun cp -> let th = MATCH_MP cp (CONJ jl (MATCH_MP cvv jl)) in
        REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)])));
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`;
    `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
           ((ys:num->C->bool) j) (ts j) ((c1:num->A) j)`;
    `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
           ((ys:num->C->bool) j) (ts j) ((c2:num->A) j)`;
    `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
           ((ys:num->C->bool) j) (ts j) ((c3:num->A) j)`;
    `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
           ((ys:num->C->bool) j) (ts j) ((c4:num->A) j)`;
    `curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
       (t,(ys:num->C->bool),ts) c1`;
    `curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
       (t,(ys:num->C->bool),ts) c2`;
    `curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
       (t,(ys:num->C->bool),ts) c3`;
    `curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
       (t,(ys:num->C->bool),ts) c4`;
    `n1:int`; `n2:int`; `n3:int`; `n4:int`]
   CURVE_COVER_FIBRE_COMBINATION)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[curve_cover_point_divisor] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "pts" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "good")
   (CONJUNCTS_THEN2 (LABEL_TAC "rd1") (CONJUNCTS_THEN2 (LABEL_TAC "rd2")
     (CONJUNCTS_THEN2 (LABEL_TAC "supp") (LABEL_TAC "onf"))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "good" (fun g ->
   USE_THEN "rd1" (fun ra -> USE_THEN "rd2" (fun rb -> USE_THEN "prin"
    (fun p -> USE_THEN "supp" (fun sp ->
      MP_TAC(MATCH_MP CURVE_COVER_FIBRE_NORMAL_FORM
       (CONJ c (CONJ a (CONJ g (CONJ ra (CONJ rb (CONJ p sp)))))))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (CONJUNCTS_THEN2 (LABEL_TAC "og")
   (LABEL_TAC "alt"))) THEN
  EXISTS_TAC `gf:B` THEN USE_THEN "alt" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`] THEN
  DISCH_THEN(LABEL_TAC "jp") THEN
  USE_THEN "jp" (fun jp -> USE_THEN "dp1" (fun dp -> USE_THEN "og" (fun og ->
    REWRITE_TAC[MATCH_MP og (MATCH_MP dp (CONJUNCT1(CONJUNCT2 jp)))]))) THEN
  USE_THEN "jp" (fun jp -> USE_THEN "onf" (fun onf ->
    ACCEPT_TAC(MATCH_MP onf jp))));;

(* ------------------------------------------------------------------------- *)
(* An element z of K0 is the class of the point divisor of its coordinates   *)
(* minus the point divisor of the coordinates 0; both have degree t.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts z.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     z IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> z = right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_sub
                 (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                      z))
                 (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                   (\j. ring_0 k))) /\
         frag_sub
           (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
             (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z))
           (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
             (\j. ring_0 k))
         IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
         curve_divisor_degree (k,l) h
          (frag_sub
            (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
              (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z))
            (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
              (\j. ring_0 k))) = &0 /\
         (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z j
                  IN v /\
                  (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z j
                   = ring_0 k \/
                   ~(ring_inv k
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                         z j) IN v)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat zk" THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vs" (el 4 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "zk" (fun zk ->
    let hyp = CONJ c (CONJ g (CONJ a zk)) in
    let cs = CONJUNCTS(MATCH_MP CURVE_COVER_K0_COORDINATES hyp)
    and ds = CONJUNCTS(MATCH_MP CURVE_COVER_K0_DIVISOR hyp) in
    LABEL_TAC "cv" (el 0 cs) THEN LABEL_TAC "ex" (el 1 cs) THEN
    LABEL_TAC "fx" (el 0 ds) THEN LABEL_TAC "zc" (el 1 ds))))) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "dat" (fun a ->
    LABEL_TAC "f0" (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE (CONJ vs a)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "fx" (fun f ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR
               (CONJ c (CONJ a f))) in
    LABEL_TAC "gx" (el 0 ths) THEN LABEL_TAC "dx" (el 5 ths)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "f0" (fun f ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR
               (CONJ c (CONJ a f))) in
    LABEL_TAC "g0d" (el 0 ths) THEN LABEL_TAC "d0" (el 5 ths)))) THEN
  USE_THEN "cv" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM curve_cover_base_divisor] THEN
  USE_THEN "ex" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
  USE_THEN "dx" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "d0" (fun th -> REWRITE_TAC[th; INT_SUB_REFL]) THEN
  CONJ_TAC THENL
   [USE_THEN "zc" ACCEPT_TAC;
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The product in K0: with E_z the point divisor of the coordinates of z and *)
(* E0 that of the coordinates 0, the divisor E_x + E_x' - E_(x x') - E0 is   *)
(* principal.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_MUL_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x x'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     x' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> group_mul (curve_pic0 (k,l) h) x x' IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
         frag_sub
          (frag_add
            (frag_cmul (&1)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x)))
            (frag_cmul (&1)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                   x'))))
          (frag_add
            (frag_cmul (&1)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                   (group_mul (curve_pic0 (k,l) h) x x'))))
            (frag_cmul (&1)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (\j. ring_0 k))))
         IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk xk'" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fl" (el 1 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) x x' IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mk" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY (fun (zn,sfx) ->
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN zn (fun zk ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
                 (CONJ c (CONJ g (CONJ a zk)))) in
      LABEL_TAC ("c"^sfx) (el 0 ths) THEN LABEL_TAC ("g"^sfx) (el 1 ths) THEN
      LABEL_TAC ("d"^sfx) (el 2 ths))))))
   ["xk","1"; "xk'","2"; "mk","3"] THEN
  ABBREV_TAC
   `da = curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts)
           (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x)` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `db = curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts)
           (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x')` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `dc = curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts)
           (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
              (group_mul (curve_pic0 (k,l) h) x x'))` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `dz = curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts) (\j. ring_0 k)` THEN
  POP_ASSUM(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_sub (da:(B->bool)frag) dz`; `frag_sub (db:(B->bool)frag) dz`]
   CURVE_PIC0_MUL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "c2" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "c3" SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_add (frag_sub (da:(B->bool)frag) dz) (frag_sub db dz)`;
    `frag_sub (dc:(B->bool)frag) dz`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `frag_sub (da:(B->bool)frag) dz`; `frag_sub (db:(B->bool)frag) dz`]
       GROUP_MUL) THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
      USE_THEN "d1" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "d2" (fun th -> REWRITE_TAC[th; INT_ADD_LID])];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* What the polar part lemmas of one fibre need, for the fibre over ys j     *)
(* with its coordinate ts j; and the uniformizer u j = r1 (ts j) at ys j.    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_FIBRE_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> field_extension (k,l) h /\ valuation_subring k v /\
         absolute_value k abv /\
         (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
         component_chart (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) /\
         curve_has_principal_divisors (k,l) h /\
         (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
         field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
         field k /\
         (!j. j < t
              ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                    (ys j) /\
                  ~(ys j IN nodes1) /\ ts j IN w1 /\
                  curve_ord fb (ys j) (r1 (ts j)) = &1 /\
                  (!P. P IN dom1 /\ pm1 P = ys j
                       ==> ts j IN P /\
                           curve_eval (k,l) h P (ts j) IN v /\
                           (curve_eval (k,l) h P (ts j) = ring_0 k \/
                            ~(ring_inv k (curve_eval (k,l) h P (ts j)) IN
                              v))) /\
                  ys j subring_of fb /\
                  r1 (ts j) IN ring_carrier fb /\
                  ~(r1 (ts j) = ring_0 fb) /\
                  r1 (ts j) IN ys j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat" THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)
    and c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    REWRITE_TAC[el 0 bs; el 4 bs; el 5 bs; el 6 bs; c1; el 0 fs; el 3 fs;
                el 4 fs; el 7 fs; el 8 fs; el 10 fs] THEN
    LABEL_TAC "rc1" (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
      (el 5 fs))))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "yd" (el 2 (CONJUNCTS
    (GEN_REWRITE_RULE I [curve_cover_coordinates] th)))) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "yd" (fun yd ->
    let cs = CONJUNCTS(MATCH_MP yd jl) in
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [component_chart_coordinate]
                (el 2 cs)) in
    LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "nj" (el 1 cs) THEN
    LABEL_TAC "zw" (el 0 ds) THEN LABEL_TAC "un" (el 1 ds) THEN
    LABEL_TAC "uo" (el 2 ds) THEN LABEL_TAC "zp" (el 3 ds))) THEN
  USE_THEN "zw" (fun zw -> USE_THEN "rc1" (fun rc ->
    LABEL_TAC "uc" (MATCH_MP rc zw))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "pj" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS
      (MATCH_MP CURVE_PLACE_IMP th))));
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "uo" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The group law in the coordinates, before absolute values. For x, x' in    *)
(* K0 with coordinates a j, a' j, and a'' j the coordinates of x x': either  *)
(* a'' j = a j + a' j for all j, or there is c, not 0, in v with             *)
(* (a'' j - (a j + a' j)) / c and a j a' j / c in v for all j and            *)
(* a j a' j / c a unit of v for some j.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_MUL_COORDINATES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x x'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     x' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                    (group_mul (curve_pic0 (k,l) h) x x') j =
                  ring_add k
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                      x j)
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                      x' j)) \/
         ?c. c IN v /\ ~(c = ring_0 k) /\
             (!j. j < t
                  ==> ring_div k
                       (ring_sub k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) (group_mul (curve_pic0 (k,l) h) x x')
                            j)
                         (ring_add k
                           (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) x j)
                           (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) x' j))) c IN v /\
                      ring_div k
                       (ring_mul k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x j)
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x' j)) c IN v) /\
             ?j. j < t /\
                 ~(ring_div k
                    (ring_mul k
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                         (t,ys,ts) x j)
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                         (t,ys,ts) x' j)) c = ring_0 k) /\
                 ring_inv k
                  (ring_div k
                    (ring_mul k
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                         (t,ys,ts) x j)
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                         (t,ys,ts) x' j)) c) IN v`,
  let bl1 = prove
   (`!p q r. ((if p then &1 else &0) + (if q then &1 else &0)) -
             (&1 + (if r then &1 else &0)) = &0:int ==> p \/ q`,
    REPEAT GEN_TAC THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`] THEN
    REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV)
  and bl2 = prove
   (`!p q r. ((if p then &1 else &0) + (if q then &1 else &0)) -
             ((if r then &1 else &0) + &1) = &0:int ==> p \/ q`,
    REPEAT GEN_TAC THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`] THEN
    REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV)
  and bl3 = prove
   (`!p q r. (&1 + (if p then &1 else &0)) -
             ((if q then &1 else &0) + (if r then &1 else &0)) = &0:int
             ==> q \/ r`,
    REPEAT GEN_TAC THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`] THEN
    REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV)
  and bl4 = prove
   (`!p q r. ((if p then &1 else &0) + &1) -
             ((if q then &1 else &0) + (if r then &1 else &0)) = &0:int
             ==> q \/ r`,
    REPEAT GEN_TAC THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`; `r:bool`] THEN
    REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV)
  and l4 = prove
   (`!(pa:B->bool) pa' pa'' p0.
        (pa'' = pa \/ pa'' = pa') /\ (p0 = pa \/ p0 = pa') /\
        (pa = pa'' \/ pa = p0) /\ (pa' = pa'' \/ pa' = p0)
        ==> pa'' = pa /\ p0 = pa' \/ pa'' = pa' /\ p0 = pa`,
    SMT_TAC[]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk xk'" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "xk'" (fun xk' ->
    let th = MATCH_MP CURVE_COVER_K0_MUL_PRINCIPAL
              (CONJ c (CONJ g (CONJ a (CONJ xk xk')))) in
    LABEL_TAC "mk" (CONJUNCT1 th) THEN
    LABEL_TAC "prin" (CONJUNCT2 th)))))) THEN
  MAP_EVERY (fun (zn,vn) ->
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN zn (fun zk ->
      LABEL_TAC vn (el 3 (CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
        (CONJ c (CONJ g (CONJ a zk)))))))))))
   ["xk","v1"; "xk'","v2"; "mk","v3"] THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "z0" (REWRITE_RULE[RING_OF_NUM_0]
    (CONJUNCT1(SPEC `0` (MATCH_MP CURVE_COVER_RESIDUE_OF_NUM th))))) THEN
  SUBGOAL_THEN
   `!j:num. j < t
            ==> ring_0 k IN v /\
                (ring_0 k:A = ring_0 k \/
                 ~(ring_inv k (ring_0 k) IN (v:A->bool)))`
   (LABEL_TAC "v4") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "z0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `ca = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts) x` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `cb = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts) x'` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `cm = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts)
           (group_mul (curve_pic0 (k,l) h) x x')` THEN
  POP_ASSUM(K ALL_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `ca:num->A`; `cb:num->A`; `cm:num->A`;
    `\j:num. ring_0 (k:A ring)`; `&1:int`; `&1:int`; `&1:int`; `&1:int`]
   CURVE_COVER_POINT_COMBINATION_NORMAL_FORM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (CONJUNCTS_THEN2 (LABEL_TAC "onf")
   (LABEL_TAC "alt"))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "av",2; "ub",3; "ch1",4; "hpd",5; "deg1",6; "ffb",7;
      "feb",8; "carb",9; "fk",10; "fj",11])) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "cp"
    (CONJUNCT1(MATCH_MP CURVE_COVER_COORDINATES_POINT th))) THEN
  USE_THEN "ch1" (fun th -> LABEL_TAC "dp1" (el 1 (CONJUNCTS
    (MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vk" (el 13 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "alt" (DISJ_CASES_THEN2 (LABEL_TAC "g1") (LABEL_TAC "star")) THENL
   [DISJ1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    MAP_EVERY (fun (vn,sfx) ->
      USE_THEN "jl" (fun jl -> USE_THEN vn (fun vv -> USE_THEN "cp" (fun cp ->
        let th = MATCH_MP cp (CONJ jl (MATCH_MP vv jl)) in
        LABEL_TAC ("pd"^sfx) (CONJUNCT1 th) THEN
        LABEL_TAC ("pm"^sfx) (CONJUNCT1(CONJUNCT2 th)) THEN
        LABEL_TAC ("pe"^sfx) (CONJUNCT2(CONJUNCT2 th))))))
     ["v1","1"; "v2","2"; "v3","3"; "v4","4"] THEN
    SUBGOAL_THEN
     `!P. P IN dom1 /\ pm1 P = (ys:num->C->bool) j
          ==> ((if P = curve_chart_point (k,l) (h:A->B) (dom1,pm1) (ys j)
                         (ts j) (ca j) then &1 else &0) +
               (if P = curve_chart_point (k,l) h (dom1,pm1) (ys j)
                         (ts j) (cb j) then &1 else &0)) -
              ((if P = curve_chart_point (k,l) h (dom1,pm1) (ys j)
                         (ts j) (cm j) then &1 else &0) +
               (if P = curve_chart_point (k,l) h (dom1,pm1) (ys j)
                         (ts j) (ring_0 k) then &1 else &0)) = &0:int`
     (LABEL_TAC "zf") THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
      USE_THEN "jl" (fun jl -> USE_THEN "pf" (fun pf -> USE_THEN "onf"
       (fun onf -> REWRITE_TAC[GSYM(MATCH_MP onf (CONJ jl pf))]))) THEN
      USE_THEN "g1" SUBST1_TAC THEN MATCH_MP_TAC CURVE_ORD_1 THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      USE_THEN "dp1" MATCH_MP_TAC THEN
      USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (ca j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (cb j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (cm j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (ring_0 k)`] l4) THEN
    ANTS_TAC THENL
     [USE_THEN "zf" (fun zf ->
        let inst pd pm = USE_THEN pd (fun a -> USE_THEN pm (fun b ->
          MP_TAC(REWRITE_RULE[] (MATCH_MP zf (CONJ a b))))) in
        REPEAT CONJ_TAC THENL
         [inst "pd3" "pm3" THEN MATCH_ACCEPT_TAC bl1;
          inst "pd4" "pm4" THEN MATCH_ACCEPT_TAC bl2;
          inst "pd1" "pm1" THEN MATCH_ACCEPT_TAC bl3;
          inst "pd2" "pm2" THEN MATCH_ACCEPT_TAC bl4]);
      ALL_TAC] THEN
    USE_THEN "pe3" (fun th3 -> USE_THEN "pe4" (fun th4 ->
      let evq qq = AP_THM (AP_TERM `curve_eval (k,l) (h:A->B)` qq)
                     `(ts:num->B) j` in
      DISCH_THEN(DISJ_CASES_THEN (fun th ->
        let q1 = CONJUNCT1 th and q2 = CONJUNCT2 th in
        REWRITE_TAC[TRANS (SYM th3) (evq q1)] THEN
        MP_TAC(TRANS (SYM th4) (evq q2)))))) THEN
    USE_THEN "pe1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pe2" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC RING_ADD_RZERO; MATCH_MP_TAC RING_ADD_LZERO] THEN
    USE_THEN "vk" MATCH_MP_TAC THENL
     [USE_THEN "jl" (fun jl -> USE_THEN "v1" (fun vv ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP vv jl))));
      USE_THEN "jl" (fun jl -> USE_THEN "v2" (fun vv ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP vv jl))))];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  USE_THEN "star" (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `eps:B`
   (X_CHOOSE_THEN `c2:C`
    (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
     (CONJUNCTS_THEN2 (LABEL_TAC "cni") (CONJUNCTS_THEN2 (LABEL_TAC "ew")
      (CONJUNCTS_THEN2 (LABEL_TAC "geq") (CONJUNCTS_THEN2 (LABEL_TAC "ereg")
       (CONJUNCTS_THEN2 (LABEL_TAC "c2k") (CONJUNCTS_THEN2 (LABEL_TAC "c2e")
        (LABEL_TAC "pole")))))))))))) THEN
  EXISTS_TAC `c:A` THEN
  USE_THEN "cv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ring_div k (ring_sub k (cm j) (ring_add k (ca j) (cb j))) c IN
            v /\
            ring_div k (ring_mul k (ca j) (cb j)) c IN v /\
            ?rg. rg IN (ys:num->C->bool) j /\
                 (r1:B->C) eps =
                 ring_add fb rg
                  (ring_add fb
                    (ring_mul fb
                      ((s:A->C)
                        (ring_div k
                          (ring_sub k (cm j) (ring_add k (ca j) (cb j))) c))
                      (ring_inv fb (r1 (ts j))))
                    (ring_mul fb
                      (s (ring_div k (ring_mul k (ca j) (cb j)) c))
                      (ring_pow fb (ring_inv fb (r1 (ts j))) 2)))`
   (LABEL_TAC "fib") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    MAP_EVERY (fun (vn,sfx) ->
      USE_THEN "jl" (fun jl -> USE_THEN vn (fun vv -> USE_THEN "cp" (fun cp ->
        let th = MATCH_MP cp (CONJ jl (MATCH_MP vv jl)) in
        LABEL_TAC ("pd"^sfx) (CONJUNCT1 th) THEN
        LABEL_TAC ("pm"^sfx) (CONJUNCT1(CONJUNCT2 th)) THEN
        LABEL_TAC ("pe"^sfx) (CONJUNCT2(CONJUNCT2 th))))))
     ["v1","1"; "v2","2"; "v3","3"; "v4","4"] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP fj jl)))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "onf" (fun onf ->
      ASSUME_TAC(REWRITE_RULE[jl] (SPEC `j:num` onf)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `(ys:num->C->bool) j`; `(ts:num->B) j`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (ca j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (cb j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (cm j)`;
      `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
         (ts j) (ring_0 k)`;
      `(ca:num->A) j`; `(cb:num->A) j`; `(cm:num->A) j`; `c:A`; `eps:B`;
      `gf:B`] COMPONENT_CHART_FIBRE_POLAR_PART_ADD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "fib" (fun fib ->
      let th = MATCH_MP fib jl in
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]));
    ALL_TAC] THEN
  USE_THEN "pole" (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
   (LABEL_TAC "np"))) THEN
  EXISTS_TAC `j:num` THEN USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fib" (fun fib ->
    let th = MATCH_MP fib jl in
    LABEL_TAC "lv" (CONJUNCT1 th) THEN
    LABEL_TAC "qv" (CONJUNCT1(CONJUNCT2 th)) THEN
    X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
      (LABEL_TAC "e1eq")) (CONJUNCT2(CONJUNCT2 th)))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    let cs = CONJUNCTS(MATCH_MP fj jl) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i cs))
     ["pj",0; "ysub",5; "uc",6; "un",7; "uy",8])) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "evp" (el 8 (CONJUNCTS
    (MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th)))) THEN
  USE_THEN "ch1" (fun ch -> USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
    let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP ch)) in
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "sc" (el 0 ths) THEN LABEL_TAC "sker" (el 3 ths)))) THEN
  MP_TAC(ISPECL
   [`fb:C ring`; `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`; `rg:C`;
    `(s:A->C)
      (ring_div k (ring_sub k (cm (j:num))
                              (ring_add k (ca j) (cb j))) c)`;
    `(s:A->C) (ring_div k (ring_mul k (ca (j:num)) (cb j)) c)`; `2`]
   FIELD_POLAR_PART_TOP_NONZERO) THEN
  ANTS_TAC THENL
   [USE_THEN "e1eq" (fun th -> REWRITE_TAC[SYM th]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "lv" (fun lv -> USE_THEN "pj" (fun pj -> USE_THEN "evp"
       (fun ev ->
        let si = MP (ISPECL [`s:A->C`; `v:A->bool`; rand(rator(concl lv))]
                       FUN_IN_IMAGE) lv in
        ACCEPT_TAC(CONJUNCT1(MATCH_MP
          (el 0 (CONJUNCTS(MATCH_MP ev pj))) si)))));
      USE_THEN "qv" (fun qv -> USE_THEN "sc" (fun sc ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP sc qv))))];
    ALL_TAC] THEN
  USE_THEN "qv" (fun qv -> USE_THEN "sker" (fun sk ->
    REWRITE_TAC[MATCH_MP sk qv; DE_MORGAN_THM])));;

(* ------------------------------------------------------------------------- *)
(* The group law is additive modulo products: for x, x' in K0 and all j,     *)
(*    abv (d_j(x x') - (d_j(x) + d_j(x'))) <= rho(x) rho(x').                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_COORDINATE_ADD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x x'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     x' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> !j. j < t
             ==> abv (ring_sub k
                       (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                          (t,ys,ts) (group_mul (curve_pic0 (k,l) h) x x') j)
                       (ring_add k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x j)
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x' j))) <=
                 curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x *
                 curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x'`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk xk'" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["av",2; "ub",3; "fk",10])) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vk" (el 13 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "xk'" (fun xk' ->
    let hyp = CONJ c (CONJ g (CONJ a (CONJ xk xk'))) in
    LABEL_TAC "mk" (CONJUNCT1(MATCH_MP CURVE_COVER_K0_MUL_PRINCIPAL hyp)) THEN
    LABEL_TAC "core" (MATCH_MP CURVE_COVER_K0_MUL_COORDINATES hyp)))))) THEN
  MAP_EVERY (fun (zn,vn) ->
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN zn (fun zk -> USE_THEN "vk" (fun vk ->
      let vv = el 3 (CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
                 (CONJ c (CONJ g (CONJ a zk))))) in
      LABEL_TAC vn (GEN `j:num` (DISCH `j < t`
        (MATCH_MP vk (CONJUNCT1(UNDISCH(SPEC `j:num` vv))))))))))))
   ["xk","k1"; "xk'","k2"; "mk","k3"] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ra0")
   (CONJUNCTS_THEN2 (LABEL_TAC "rab") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x':(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rb0")
   (CONJUNCTS_THEN2 (LABEL_TAC "rbb") (K ALL_TAC))) THEN
  ABBREV_TAC
   `ca = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts) x` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `cb = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts) x'` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `cm = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,(ys:num->C->bool),ts)
           (group_mul (curve_pic0 (k,l) h) x x')` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `ra = curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
           (t,(ys:num->C->bool),ts) x` THEN
  POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC
   `rb = curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
           (t,(ys:num->C->bool),ts) x'` THEN
  POP_ASSUM(K ALL_TAC) THEN
  USE_THEN "core" (DISJ_CASES_THEN2 (LABEL_TAC "eqs") MP_TAC) THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "eqs" (fun eq ->
      REWRITE_TAC[MATCH_MP eq jl])) THEN
    SUBGOAL_THEN
     `ring_sub k (ring_add k ((ca:num->A) j) (cb j))
                 (ring_add k (ca j) (cb j)) = ring_0 k`
     SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_ADD THEN
      CONJ_TAC THENL
       [USE_THEN "k1" MATCH_MP_TAC; USE_THEN "k2" MATCH_MP_TAC] THEN
      USE_THEN "jl" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 (LABEL_TAC "cv")
   (CONJUNCTS_THEN2 (LABEL_TAC "cn") (CONJUNCTS_THEN2 (LABEL_TAC "lq")
     (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "il")
       (CONJUNCTS_THEN2 (LABEL_TAC "qn") (LABEL_TAC "qi")))))))) THEN
  USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk cv))) THEN
  SUBGOAL_THEN `(abv:A->real) c <= ra * rb` (LABEL_TAC "cbd") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `abv:A->real`;
      `ring_mul k ((ca:num->A) i) (cb i)`; `c:A`]
     ABSOLUTE_VALUE_UNIT_BALL_DIV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [USE_THEN "k1" MATCH_MP_TAC; USE_THEN "k2" MATCH_MP_TAC] THEN
        USE_THEN "il" ACCEPT_TAC;
        USE_THEN "il" (fun il -> USE_THEN "lq" (fun lq ->
          ACCEPT_TAC(CONJUNCT2(MATCH_MP lq il))))];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "av" (fun av -> USE_THEN "il" (fun il -> USE_THEN "k1" (fun k1 ->
     USE_THEN "k2" (fun k2 ->
      REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_MUL
        (CONJ av (CONJ (MATCH_MP k1 il) (MATCH_MP k2 il)))])))) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    USE_THEN "il" (fun il -> USE_THEN "rab" (fun r ->
      REWRITE_TAC[MATCH_MP r il])) THEN
    USE_THEN "il" (fun il -> USE_THEN "rbb" (fun r ->
      REWRITE_TAC[MATCH_MP r il])) THEN
    CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "k1" MATCH_MP_TAC; USE_THEN "k2" MATCH_MP_TAC] THEN
    USE_THEN "il" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abv:A->real) c` THEN
  USE_THEN "cbd" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`;
    `ring_sub k ((cm:num->A) j) (ring_add k (ca j) (cb j))`; `c:A`]
   ABSOLUTE_VALUE_UNIT_BALL_DIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [USE_THEN "k3" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC;
        MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
         [USE_THEN "k1" MATCH_MP_TAC; USE_THEN "k2" MATCH_MP_TAC] THEN
        USE_THEN "jl" ACCEPT_TAC];
      USE_THEN "jl" (fun jl -> USE_THEN "lq" (fun lq ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP lq jl))))];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The radius of an element of K0: its coordinates lie in the field, the     *)
(* radius lies between 0 and 1 and bounds the coordinates; and abv is        *)
(* nonarchimedean.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_RADIUS_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts z.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     z IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> nonarchimedean_absolute_value k abv /\
         (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z j
                  IN ring_carrier k) /\
         &0 <= curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) z /\
         curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) z <= &1 /\
         (!j. j < t
              ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                         z j) <=
                  curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat zk" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vs",1; "av",2; "ub",3])) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "vk" (el 13 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "zk" (fun zk ->
    LABEL_TAC "cv" (el 3 (CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
      (CONJ c (CONJ g (CONJ a zk))))))))))  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `z:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
   (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) (K ALL_TAC))) THEN
  REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE; REAL_POS] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
              (t,(ys:num->C->bool),ts) z j IN ring_carrier k /\
            curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) z j IN v`
   (LABEL_TAC "ck") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "cv" (fun cv ->
      USE_THEN "vk" (fun vk ->
        let th = CONJUNCT1(MATCH_MP cv jl) in
        REWRITE_TAC[th; MATCH_MP vk th])));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_UNIT_BALL_NONARCHIMEDEAN THEN
    EXISTS_TAC `v:A->bool` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "ck" (fun ck ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP ck jl))));
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "ck" (fun ck ->
      USE_THEN "ub" (fun ub ->
        let th = MATCH_MP ck jl in
        ACCEPT_TAC(EQ_MP (MATCH_MP ub (CONJUNCT1 th)) (CONJUNCT2 th)))))]);;

(* ------------------------------------------------------------------------- *)
(* The radius and the group law: rho(x x') <= max (rho x) (rho x') and       *)
(* rho(x^-1) = rho(x).                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_RADIUS_MUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x x'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     x' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
           (group_mul (curve_pic0 (k,l) h) x x') <=
         max (curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x)
             (curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x') /\
         curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
           (group_inv (curve_pic0 (k,l) h) x) =
         curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk xk'" THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; CURVE_COVER_K0_RADIUS_LE] THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) x x' IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) /\
    group_inv (curve_pic0 (k,l) (h:A->B)) x IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (CONJUNCTS_THEN2 (LABEL_TAC "mk") (LABEL_TAC "yk")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL; MATCH_MP_TAC IN_SUBGROUP_INV] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) x
      (group_inv (curve_pic0 (k,l) h) x) = group_id (curve_pic0 (k,l) h)`
   (LABEL_TAC "xy") THENL
   [MATCH_MP_TAC GROUP_MUL_RINV THEN
    USE_THEN "sg" (fun th -> MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET]
      (MATCH_MP SUBGROUP_OF_IMP_SUBSET th))) THEN
    USE_THEN "xk" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    USE_THEN "xk" (fun xk -> USE_THEN "xk'" (fun xk' -> USE_THEN "mk"
     (fun mk -> USE_THEN "yk" (fun yk ->
      let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk))
      and fx' = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk'))
      and fm = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk))
      and fy = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp yk)) in
      LABEL_TAC "na" (el 0 fx) THEN
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["ka",el 1 fx; "ra0",el 2 fx; "ra1",el 3 fx; "rab",el 4 fx;
        "kb",el 1 fx'; "rb1",el 3 fx'; "rbb",el 4 fx';
        "km",el 1 fm;
        "ky",el 1 fy; "ry0",el 2 fy; "ry1",el 3 fy; "ryb",el 4 fy] THEN
      LABEL_TAC "add" (MATCH_MP CURVE_COVER_K0_COORDINATE_ADD
        (hyp (CONJ xk xk'))) THEN
      LABEL_TAC "ady" (MATCH_MP CURVE_COVER_K0_COORDINATE_ADD
        (hyp (CONJ xk yk)))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))))) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cb",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x'`;
    "cm",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_mul (curve_pic0 (k,l) h) x x')`;
    "cy",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) (group_inv (curve_pic0 (k,l) h) x)`;
    "ra",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "rb",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) x'`;
    "ry",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) (group_inv (curve_pic0 (k,l) h) x)`] THEN
  SUBGOAL_THEN
   `!j. j < t ==> (abv:A->real) (ring_add k (ca j) (cy j)) <= ra * ry`
   (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ady" (fun ad ->
      MP_TAC(MATCH_MP ad jl))) THEN
    USE_THEN "xy" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "cid" (fun ci ->
      REWRITE_TAC[MATCH_MP ci jl])) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "ky" (fun ky ->
     USE_THEN "av" (fun av ->
      let ac = MATCH_MP RING_ADD (CONJ (MATCH_MP ka jl) (MATCH_MP ky jl)) in
      REWRITE_TAC[MATCH_MP RING_SUB_LZERO ac;
                  MATCH_MP ABSOLUTE_VALUE_NEG (CONJ av ac)]))));
    ALL_TAC] THEN
  SUBGOAL_THEN `(ra:real) * rb <= ra /\ ra * ry <= ra /\ ra * ry <= ry`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1") (CONJUNCTS_THEN2 (LABEL_TAC "p2")
     (LABEL_TAC "p3"))) THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`ra:real`; `rb:real`; `&1`] REAL_LE_LMUL);
      MP_TAC(SPECL [`ra:real`; `ry:real`; `&1`] REAL_LE_LMUL);
      MP_TAC(SPECL [`ra:real`; `&1`; `ry:real`] REAL_LE_RMUL)] THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ra0" MP_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "kb" (fun kb ->
     USE_THEN "km" (fun km -> USE_THEN "na" (fun na ->
      let ac = MATCH_MP RING_ADD (CONJ (MATCH_MP ka jl) (MATCH_MP kb jl)) in
      let sc = MATCH_MP RING_SUB (CONJ (MATCH_MP km jl) ac) in
      SUBST1_TAC(SYM(MATCH_MP
       (RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`)
       (CONJ (MATCH_MP km jl) ac))) THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
       (CONJ na (CONJ sc ac))) THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
       (CONJ na (CONJ (MATCH_MP ka jl) (MATCH_MP kb jl))))))))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "add" (fun ad -> USE_THEN "rab"
     (fun ra -> USE_THEN "rbb" (fun rb ->
      MAP_EVERY (fun th -> MP_TAC(MATCH_MP th jl)) [ad; ra; rb])))) THEN
    USE_THEN "p1" MP_TAC THEN REAL_ARITH_TAC;
    USE_THEN "ra0" ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "ky" (fun ky ->
     USE_THEN "na" (fun na ->
      let ac = MATCH_MP RING_ADD (CONJ (MATCH_MP ka jl) (MATCH_MP ky jl)) in
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(MATCH_MP
       (RING_RULE `!r x y:A. ring_sub r (ring_add r x y) x = y`)
       (CONJ (MATCH_MP ka jl) (MATCH_MP ky jl)))] THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE
       (CONJ na (CONJ ac (MATCH_MP ka jl)))))))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "sm" (fun sm -> USE_THEN "rab"
     (fun ra -> MAP_EVERY (fun th -> MP_TAC(MATCH_MP th jl)) [sm; ra]))) THEN
    USE_THEN "p2" MP_TAC THEN REAL_ARITH_TAC;
    USE_THEN "ry0" ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "ky" (fun ky ->
     USE_THEN "na" (fun na ->
      let ac = MATCH_MP RING_ADD (CONJ (MATCH_MP ka jl) (MATCH_MP ky jl)) in
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(MATCH_MP
       (RING_RULE `!r x y:A. ring_sub r (ring_add r x y) y = x`)
       (CONJ (MATCH_MP ka jl) (MATCH_MP ky jl)))] THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE
       (CONJ na (CONJ ac (MATCH_MP ky jl)))))))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "sm" (fun sm -> USE_THEN "ryb"
     (fun ry -> MAP_EVERY (fun th -> MP_TAC(MATCH_MP th jl)) [sm; ry]))) THEN
    USE_THEN "p3" MP_TAC THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* 4. MULTIPLICATION BY p ON THE LEVELS.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The p-th power in K0: the divisor p E_x - E_(x^p) - (p - 1) E0 is         *)
(* principal (written as the combination with the coefficients p, 0, 1 and   *)
(* p - 1).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POW_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     1 <= p
     ==> group_pow (curve_pic0 (k,l) h) x p IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
         frag_sub
          (frag_add
            (frag_cmul (&p)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x)))
            (frag_cmul (&0)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x))))
          (frag_add
            (frag_cmul (&1)
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                   (group_pow (curve_pic0 (k,l) h) x p))))
            (frag_cmul (&(p - 1))
              (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
                (\j. ring_0 k))))
         IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk p1" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fl" (el 1 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mk" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY (fun (zn,sfx) ->
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN zn (fun zk ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
                 (CONJ c (CONJ g (CONJ a zk)))) in
      LABEL_TAC ("c"^sfx) (el 0 ths) THEN LABEL_TAC ("g"^sfx) (el 1 ths) THEN
      LABEL_TAC ("d"^sfx) (el 2 ths))))))
   ["xk","1"; "mk","3"] THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["da",`curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x)`;
    "dc",`curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
               (group_pow (curve_pic0 (k,l) h) x p))`;
    "dz",`curve_cover_point_divisor (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) (\j. ring_0 k)`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_sub (da:(B->bool)frag) dz`;
    `p:num`] CURVE_PIC0_COSET_POW) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "c3" SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_cmul (&p) (frag_sub (da:(B->bool)frag) dz)`;
    `frag_sub (dc:(B->bool)frag) dz`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_CMUL THEN USE_THEN "g1" ACCEPT_TAC;
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
      USE_THEN "d1" (fun th -> REWRITE_TAC[th; INT_MUL_RZERO])];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_SUB th)]) THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* The p-th power in the coordinates, before absolute values. For x in K0    *)
(* with coordinates a j, and b j the coordinates of x^p: either all a j and  *)
(* b j are 0, or there are c, not 0, in v and a function e1 on the residue   *)
(* curve, regular off the ys j, with one constant value at all the nodes     *)
(* and a pole of order at least 2 at some ys j, such that for all j both     *)
(* (b j - p a j) / c and (- a j)^p / c lie in v, and e1 has at ys j the      *)
(* polar part s ((b j - p a j) / c) / u j + s ((- a j)^p / c) / u j^p        *)
(* whenever abv p * abv (a j) pow 2 < abv c.                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POW_COORDINATES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     prime p
     ==> (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j
                  = ring_0 k /\
                  curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                    (group_pow (curve_pic0 (k,l) h) x p) j = ring_0 k) \/
         ?c e1 c2.
            c IN v /\ ~(c = ring_0 k) /\ e1 IN ring_carrier fb /\
            (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                 ~(y IN IMAGE ys {j | j < t})
                 ==> &0 <= curve_ord fb y e1) /\
            c2 IN IMAGE s v /\
            (!e. e < m
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xs e) e1 = c2) /\
            (?j. j < t /\ ~(ring_mul fb (r1 (ts j)) e1 IN ys j)) /\
            (!j. j < t
                 ==> ring_div k
                      (ring_sub k
                        (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                           (t,ys,ts) (group_pow (curve_pic0 (k,l) h) x p) j)
                        (ring_mul k (ring_of_num k p)
                          (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                             (t,ys,ts) x j))) c IN v /\
                     ring_div k
                      (ring_pow k
                        (ring_neg k
                          (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                             (t,ys,ts) x j)) p) c IN v /\
                     (abv (ring_of_num k p) *
                      abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                             (t,ys,ts) x j) pow 2 < abv c
                      ==> ?rg. rg IN ys j /\
                               e1 =
                               ring_add fb rg
                                (ring_add fb
                                  (ring_mul fb
                                    (s (ring_div k
                                         (ring_sub k
                                           (curve_cover_k0_coordinate (k,l) h
                                              (dom1,pm1) (t,ys,ts)
                                              (group_pow (curve_pic0 (k,l) h)
                                                 x p) j)
                                           (ring_mul k (ring_of_num k p)
                                             (curve_cover_k0_coordinate
                                                (k,l) h (dom1,pm1) (t,ys,ts)
                                                x j))) c))
                                    (ring_inv fb (r1 (ts j))))
                                  (ring_mul fb
                                    (s (ring_div k
                                         (ring_pow k
                                           (ring_neg k
                                             (curve_cover_k0_coordinate
                                                (k,l) h (dom1,pm1) (t,ys,ts)
                                                x j)) p) c))
                                    (ring_pow fb (ring_inv fb (r1 (ts j)))
                                       p)))))`,
  let bl = prove
   (`!p q r. 2 <= p /\
             &p * &1 - ((if q then &1 else &0) +
                        &(p - 1) * (if r then &1 else &0)) = &0:int
             ==> q /\ r`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_SUB
      (MATCH_MP (ARITH_RULE `2 <= p ==> 1 <= p`) th))]) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    MAP_EVERY BOOL_CASES_TAC [`q:bool`; `r:bool`] THEN
    REWRITE_TAC[] THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk pp" THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  USE_THEN "p2" (fun th -> LABEL_TAC "p1"
    (MATCH_MP (ARITH_RULE `2 <= p ==> 1 <= p`) th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "p1" (fun p1 ->
    let th = MATCH_MP CURVE_COVER_K0_POW_PRINCIPAL
              (CONJ c (CONJ g (CONJ a (CONJ xk p1)))) in
    LABEL_TAC "mk" (CONJUNCT1 th) THEN
    LABEL_TAC "prin" (CONJUNCT2 th)))))) THEN
  MAP_EVERY (fun (zn,vn) ->
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN zn (fun zk ->
      LABEL_TAC vn (el 3 (CONJUNCTS(MATCH_MP CURVE_COVER_K0_CLASS
        (CONJ c (CONJ g (CONJ a zk)))))))))))
   ["xk","v1"; "mk","v3"] THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "z0" (REWRITE_RULE[RING_OF_NUM_0]
    (CONJUNCT1(SPEC `0` (MATCH_MP CURVE_COVER_RESIDUE_OF_NUM th))))) THEN
  SUBGOAL_THEN
   `!j:num. j < t
            ==> ring_0 k IN v /\
                (ring_0 k:A = ring_0 k \/
                 ~(ring_inv k (ring_0 k) IN (v:A->bool)))`
   (LABEL_TAC "v4") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "z0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cq",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_pow (curve_pic0 (k,l) h) x p)`] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `ca:num->A`; `ca:num->A`; `cq:num->A`;
    `\j:num. ring_0 (k:A ring)`; `&p:int`; `&0:int`; `&1:int`;
    `&(p - 1):int`]
   CURVE_COVER_POINT_COMBINATION_NORMAL_FORM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "p1" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_SUB th)]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; INT_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (CONJUNCTS_THEN2 (LABEL_TAC "onf")
   (LABEL_TAC "alt"))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "av",2; "ub",3; "ch1",4; "hpd",5; "deg1",6; "ffb",7;
      "feb",8; "carb",9; "fk",10; "fj",11])) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "cp"
    (CONJUNCT1(MATCH_MP CURVE_COVER_COORDINATES_POINT th))) THEN
  USE_THEN "ch1" (fun th ->
    let cs = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "dp1" (el 1 cs) THEN
    LABEL_TAC "rc1" (el 3 (CONJUNCTS
      (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 0 cs))))) THEN
  USE_THEN "alt" (DISJ_CASES_THEN2 (LABEL_TAC "g1") (LABEL_TAC "star")) THENL
   [DISJ1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    MAP_EVERY (fun (vn,sfx) ->
      USE_THEN "jl" (fun jl -> USE_THEN vn (fun vv -> USE_THEN "cp" (fun cp ->
        let th = MATCH_MP cp (CONJ jl (MATCH_MP vv jl)) in
        LABEL_TAC ("pd"^sfx) (CONJUNCT1 th) THEN
        LABEL_TAC ("pm"^sfx) (CONJUNCT1(CONJUNCT2 th)) THEN
        LABEL_TAC ("pe"^sfx) (CONJUNCT2(CONJUNCT2 th))))))
     ["v1","1"; "v3","3"; "v4","4"] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pd1" (fun pd -> USE_THEN "pm1"
     (fun pm -> USE_THEN "onf" (fun onf ->
      MP_TAC(MATCH_MP onf (CONJ jl (CONJ pd pm))))))) THEN
    USE_THEN "g1" SUBST1_TAC THEN
    USE_THEN "pd1" (fun pd -> USE_THEN "dp1" (fun dp ->
      REWRITE_TAC[MATCH_MP CURVE_ORD_1 (MATCH_MP dp pd)])) THEN
    DISCH_THEN(fun th -> USE_THEN "p2" (fun p2 ->
      MP_TAC(MATCH_MP bl (CONJ p2 (SYM th))))) THEN
    USE_THEN "pe1" (fun th1 -> USE_THEN "pe3" (fun th3 -> USE_THEN "pe4"
     (fun th4 ->
      let evq qq = AP_THM (AP_TERM `curve_eval (k,l) (h:A->B)` qq)
                     `(ts:num->B) j` in
      DISCH_THEN(fun th ->
        let q1 = CONJUNCT1 th and q2 = CONJUNCT2 th in
        let ea = TRANS (SYM th1) (TRANS (evq q2) th4) in
        let eb = TRANS (SYM th3) (TRANS (evq (SYM q1)) th1) in
        REWRITE_TAC[eb; ea]))));
    ALL_TAC] THEN
  DISJ2_TAC THEN
  USE_THEN "star" (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `eps:B`
   (X_CHOOSE_THEN `c2:C`
    (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
     (CONJUNCTS_THEN2 (LABEL_TAC "cni") (CONJUNCTS_THEN2 (LABEL_TAC "ew")
      (CONJUNCTS_THEN2 (LABEL_TAC "geq") (CONJUNCTS_THEN2 (LABEL_TAC "ereg")
       (CONJUNCTS_THEN2 (LABEL_TAC "c2k") (CONJUNCTS_THEN2 (LABEL_TAC "c2e")
        (LABEL_TAC "pole")))))))))))) THEN
  USE_THEN "ew" (fun ew -> USE_THEN "rc1" (fun rc ->
    LABEL_TAC "e1c" (MATCH_MP rc ew))) THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `(r1:B->C) eps`; `c2:C`] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  MAP_EVERY (fun (vn,sfx) ->
    USE_THEN "jl" (fun jl -> USE_THEN vn (fun vv -> USE_THEN "cp" (fun cp ->
      let th = MATCH_MP cp (CONJ jl (MATCH_MP vv jl)) in
      LABEL_TAC ("pd"^sfx) (CONJUNCT1 th) THEN
      LABEL_TAC ("pm"^sfx) (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC ("pe"^sfx) (CONJUNCT2(CONJUNCT2 th))))))
   ["v1","1"; "v3","3"; "v4","4"] THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP fj jl)))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "onf" (fun onf ->
    ASSUME_TAC(REWRITE_RULE[jl] (SPEC `j:num` onf)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `(ys:num->C->bool) j`; `(ts:num->B) j`;
    `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
       (ts j) (ca j)`;
    `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
       (ts j) (cq j)`;
    `curve_chart_point (k,l) (h:A->B) (dom1,pm1) ((ys:num->C->bool) j)
       (ts j) (ring_0 k)`;
    `(ca:num->A) j`; `(cq:num->A) j`; `p:num`; `c:A`; `eps:B`; `gf:B`]
   COMPONENT_CHART_FIBRE_POLAR_PART_PRIME) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* At a place ys j of the datum: if e1 = rg + s lin / u + s top / u^n with   *)
(* rg regular at ys j, lin and top in v, and u e1 is not regular at ys j,    *)
(* then top is a unit of v.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_POLE_TOP_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts j lin top rg e1 n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     j < t /\ lin IN v /\ top IN v /\ rg IN ys j /\
     e1 = ring_add fb rg
           (ring_add fb (ring_mul fb (s lin) (ring_inv fb (r1 (ts j))))
              (ring_mul fb (s top) (ring_pow fb (ring_inv fb (r1 (ts j)))
                 n))) /\
     ~(ring_mul fb (r1 (ts j)) e1 IN ys j)
     ==> ~(top = ring_0 k) /\ ring_inv k top IN v`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat jl lv qv rgy e1eq np" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "ch1",4; "ffb",7; "fj",11])) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    let cs = CONJUNCTS(MATCH_MP fj jl) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i cs))
     ["pj",0; "ysub",5; "uc",6; "un",7; "uy",8])) THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "evp" (el 8 (CONJUNCTS
    (MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th)))) THEN
  USE_THEN "ch1" (fun ch -> USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
    let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP ch)) in
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "sc" (el 0 ths) THEN LABEL_TAC "sker" (el 3 ths)))) THEN
  MP_TAC(ISPECL
   [`fb:C ring`; `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`; `rg:C`;
    `(s:A->C) lin`; `(s:A->C) top`; `n:num`]
   FIELD_POLAR_PART_TOP_NONZERO) THEN
  ANTS_TAC THENL
   [USE_THEN "e1eq" (fun th -> REWRITE_TAC[SYM th]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "lv" (fun lv -> USE_THEN "pj" (fun pj -> USE_THEN "evp"
       (fun ev ->
        let si = MP (ISPECL [`s:A->C`; `v:A->bool`; `lin:A`]
                       FUN_IN_IMAGE) lv in
        ACCEPT_TAC(CONJUNCT1(MATCH_MP
          (el 0 (CONJUNCTS(MATCH_MP ev pj))) si)))));
      USE_THEN "qv" (fun qv -> USE_THEN "sc" (fun sc ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP sc qv))))];
    ALL_TAC] THEN
  USE_THEN "qv" (fun qv -> USE_THEN "sker" (fun sk ->
    REWRITE_TAC[MATCH_MP sk qv; DE_MORGAN_THM])));;

(* ------------------------------------------------------------------------- *)
(* The absolute value of c. With rho = rho(x): rho^p <= abv c <= max (abv p  *)
(* rho^2) (rho^p), and abv (b j - p a j) <= abv c for all j.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POW_LEVEL_BOUNDS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x p c e1.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     prime p /\ c IN v /\ ~(c = ring_0 k) /\
     (?j. j < t /\ ~(ring_mul fb (r1 (ts j)) e1 IN ys j)) /\
     (!j. j < t
          ==> ring_div k
               (ring_sub k
                 (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                    (t,ys,ts) (group_pow (curve_pic0 (k,l) h) x p) j)
                 (ring_mul k (ring_of_num k p)
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                      (t,ys,ts) x j))) c IN v /\
              ring_div k
               (ring_pow k
                 (ring_neg k
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                      (t,ys,ts) x j)) p) c IN v /\
              (abv (ring_of_num k p) *
               abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                      (t,ys,ts) x j) pow 2 < abv c
               ==> ?rg. rg IN ys j /\
                        e1 =
                        ring_add fb rg
                         (ring_add fb
                           (ring_mul fb
                             (s (ring_div k
                                  (ring_sub k
                                    (curve_cover_k0_coordinate (k,l) h
                                       (dom1,pm1) (t,ys,ts)
                                       (group_pow (curve_pic0 (k,l) h)
                                          x p) j)
                                    (ring_mul k (ring_of_num k p)
                                      (curve_cover_k0_coordinate
                                         (k,l) h (dom1,pm1) (t,ys,ts)
                                         x j))) c))
                             (ring_inv fb (r1 (ts j))))
                           (ring_mul fb
                             (s (ring_div k
                                  (ring_pow k
                                    (ring_neg k
                                      (curve_cover_k0_coordinate
                                         (k,l) h (dom1,pm1) (t,ys,ts)
                                         x j)) p) c))
                             (ring_pow fb (ring_inv fb (r1 (ts j)))
                                p)))))
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x pow p <=
         abv c /\
         abv c <=
         max (abv (ring_of_num k p) *
              curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x pow 2)
             (curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x pow
              p) /\
         (!j. j < t
              ==> abv (ring_sub k
                        (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                           (t,ys,ts) (group_pow (curve_pic0 (k,l) h) x p) j)
                        (ring_mul k (ring_of_num k p)
                          (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                             (t,ys,ts) x j))) <= abv c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk pp cv cn pole fib" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["av",2; "ub",3; "fk",10])) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "vk" (el 13 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    USE_THEN "xk" (fun xk -> USE_THEN "mk" (fun mk ->
      let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk))
      and fm = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk)) in
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["ka",el 1 fx; "ra0",el 2 fx; "rab",el 4 fx; "kq",el 1 fm]))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(LABEL_TAC "rmax" o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk cv))) THEN
  LABEL_TAC "pk" (ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  USE_THEN "fk" (fun th -> LABEL_TAC "nt" (MATCH_MP FIELD_NONTRIVIAL th)) THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "pz" (MATCH_MP PRIME_IMP_NZ th)) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cq",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_pow (curve_pic0 (k,l) h) x p)`;
    "ra",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ring_pow k (ring_neg k ((ca:num->A) j)) p IN ring_carrier k /\
            (abv:A->real) (ring_pow k (ring_neg k (ca j)) p) =
            abv (ca j) pow p`
   (LABEL_TAC "apw") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "ka" (fun ka ->
     USE_THEN "av" (fun av -> USE_THEN "nt" (fun nt ->
      let ak = MATCH_MP ka jl in
      let nk = MATCH_MP RING_NEG ak in
      REWRITE_TAC[MATCH_MP RING_POW nk;
                  MATCH_MP ABSOLUTE_VALUE_POW (CONJ av (CONJ nt nk));
                  MATCH_MP ABSOLUTE_VALUE_NEG (CONJ av ak)]))));
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < t ==> (abv:A->real) (ca j) pow p <= abv c`
   (LABEL_TAC "tp") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "apw" (fun apw -> USE_THEN "fib"
     (fun fib ->
      let pw = MATCH_MP apw jl and fj = MATCH_MP fib jl in
      REWRITE_TAC[GSYM(CONJUNCT2 pw)] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `abv:A->real`;
        `ring_pow k (ring_neg k ((ca:num->A) j)) p`; `c:A`]
       ABSOLUTE_VALUE_UNIT_BALL_DIV) THEN
      REWRITE_TAC[CONJUNCT1 pw; CONJUNCT1(CONJUNCT2 fj)]))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rmax" (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
        SUBST1_TAC))) THENL
     [REWRITE_TAC[REAL_POW_ZERO] THEN
      USE_THEN "pz" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tp" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC];
    USE_THEN "pole" (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "il")
     (LABEL_TAC "np"))) THEN
    USE_THEN "il" (fun il -> USE_THEN "fib" (fun fib ->
      let fj = CONJUNCTS(MATCH_MP fib il) in
      LABEL_TAC "lv" (el 0 fj) THEN LABEL_TAC "tv" (el 1 fj) THEN
      LABEL_TAC "cond" (el 2 fj))) THEN
    USE_THEN "il" (fun il -> USE_THEN "rab" (fun rab -> USE_THEN "ka"
     (fun ka -> USE_THEN "av" (fun av ->
      LABEL_TAC "ai" (MATCH_MP rab il) THEN
      LABEL_TAC "a0" (MATCH_MP ABSOLUTE_VALUE_POS
        (CONJ av (MATCH_MP ka il))))))) THEN
    ASM_CASES_TAC
     `(abv:A->real) (ring_of_num k p) * abv ((ca:num->A) i) pow 2 < abv c`
    THENL
     [FIRST_ASSUM(fun th -> USE_THEN "cond" (fun cd ->
        X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
          (LABEL_TAC "e1eq")) (MATCH_MP cd th))) THEN
      USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "il"
       (fun il -> USE_THEN "lv" (fun lv -> USE_THEN "tv" (fun tv ->
        USE_THEN "rgy" (fun rgy -> USE_THEN "e1eq" (fun ee -> USE_THEN "np"
         (fun np -> MP_TAC(MATCH_MP CURVE_COVER_POLE_TOP_UNIT
           (CONJ c (CONJ a (CONJ il (CONJ lv (CONJ tv (CONJ rgy
             (CONJ ee np)))))))))))))))) THEN
      DISCH_THEN(LABEL_TAC "unit") THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `abv:A->real`;
        `ring_pow k (ring_neg k ((ca:num->A) i)) p`; `c:A`]
       ABSOLUTE_VALUE_UNIT_BALL_DIV) THEN
      USE_THEN "il" (fun il -> USE_THEN "apw" (fun apw ->
        REWRITE_TAC[MATCH_MP apw il])) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      USE_THEN "unit" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= max a b`) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      POP_ASSUM(MP_TAC o REWRITE_RULE[REAL_NOT_LT]) THEN
      MATCH_MP_TAC(REAL_ARITH
       `y <= a ==> x <= y ==> x <= max a b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]];
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `abv:A->real`;
      `ring_sub k ((cq:num->A) j) (ring_mul k (ring_of_num k p) (ca j))`;
      `c:A`] ABSOLUTE_VALUE_UNIT_BALL_DIV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
         [USE_THEN "kq" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC;
          MATCH_MP_TAC RING_MUL THEN
          USE_THEN "pk" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "ka" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC];
        USE_THEN "jl" (fun jl -> USE_THEN "fib" (fun fib ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP fib jl))))];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

(* ------------------------------------------------------------------------- *)
(* An element of K0 other than the identity has a coordinate that is not 0,  *)
(* and a positive radius.                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_NONTRIVIAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     ~(x = group_id (curve_pic0 (k,l) h))
     ==> (?j. j < t /\
              ~(curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j =
                ring_0 k)) /\
         &0 < curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk xn" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))) THEN
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "ik" (MATCH_MP IN_SUBGROUP_ID
      (MATCH_MP CURVE_COVER_K0_SUBGROUP th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk ->
    let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS
               (CONJ c (CONJ g (CONJ a xk)))) in
    LABEL_TAC "ka" (el 1 fx) THEN LABEL_TAC "rab" (el 4 fx))))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "allz" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`]) THEN
    USE_THEN "xn" (fun th ->
      MATCH_MP_TAC(MATCH_MP (TAUT `~p ==> p ==> F`) th)) THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `pv:A`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`;
      `adom:num->(B->bool)->bool`; `t1:num->B`; `t2:num->B`;
      `q:num->A`; `wd:num->num`; `xs:num->C->bool`; `xt:num->C->bool`;
      `t:num`; `ys:num->C->bool`; `ts:num->B`;
      `x:(B->bool)frag->bool`;
      `group_id (curve_pic0 (k,l) (h:A->B))`]
     CURVE_COVER_K0_COORDINATE_INJECTIVE) THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "allz" (fun az ->
      USE_THEN "cid" (fun ci ->
        REWRITE_TAC[MATCH_MP az jl; MATCH_MP ci jl])));
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
     (LABEL_TAC "an"))) THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `(abv:A->real)
      (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
         (t,(ys:num->C->bool),ts) x j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "ka" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC;
      USE_THEN "rab" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The small levels: for x in K0, not the identity, with rho(x) < abv lam,   *)
(*    rho(x^p) = abv p rho(x)  and  abv (d_j(x^p) - p d_j(x)) < abv p rho(x) *)
(* for all j.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_LEVEL_SMALL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x.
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
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ ~(x = group_id (curve_pic0 (k,l) h))
            /\ curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (x) <
            abv lam
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (group_pow
         (curve_pic0 (k,l) h) (x) p) = abv (ring_of_num k p) *
         curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (x) /\
         !j. j < t
             ==> abv (ring_sub k (curve_cover_k0_coordinate (k,l) h
                 (dom1,pm1) (t,ys,ts) (group_pow (curve_pic0 (k,l) h) (x) p)
                 j)
                        (ring_mul k (ring_of_num k p)
                            (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) (x) j))) <
                 abv (ring_of_num k p) * curve_cover_k0_radius (k,l) h abv
                     (dom1,pm1) (t,ys,ts) (x)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base xk xn rlt" THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; CURVE_COVER_K0_RADIUS_LE] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    USE_THEN "xk" (fun xk -> USE_THEN "mk" (fun mk -> USE_THEN "xn" (fun xn ->
     USE_THEN "pp" (fun pp ->
      let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk))
      and fm = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk)) in
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["na",el 0 fx; "ka",el 1 fx; "ra0",el 2 fx; "rab",el 4 fx;
        "kq",el 1 fm; "rqb",el 4 fm;
        "rpos",CONJUNCT2(MATCH_MP CURVE_COVER_K0_NONTRIVIAL
                 (hyp (CONJ xk xn)));
        "nz",CONJUNCT1(MATCH_MP CURVE_COVER_K0_NONTRIVIAL
                 (hyp (CONJ xk xn)));
        "core",MATCH_MP CURVE_COVER_K0_POW_COORDINATES
                 (hyp (CONJ xk pp))]))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(LABEL_TAC "rmax" o CONJUNCT2 o CONJUNCT2) THEN
  LABEL_TAC "pk" (ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  USE_THEN "core" (DISJ_CASES_THEN2 (LABEL_TAC "zero") MP_TAC) THENL
   [USE_THEN "nz" (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
     MP_TAC)) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "zero" (fun z ->
      REWRITE_TAC[MATCH_MP z jl]));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `e1:C` (X_CHOOSE_THEN `c2:C`
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
    (CONJUNCTS_THEN2 (LABEL_TAC "e1c") (CONJUNCTS_THEN2 (LABEL_TAC "ereg")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2k") (CONJUNCTS_THEN2 (LABEL_TAC "c2e")
      (CONJUNCTS_THEN2 (LABEL_TAC "pole") (LABEL_TAC "fib"))))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "pp" (fun pp -> USE_THEN "cv" (fun cv ->
    USE_THEN "cn" (fun cn -> USE_THEN "pole" (fun po -> USE_THEN "fib"
     (fun fib ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_POW_LEVEL_BOUNDS
       (CONJ c (CONJ g (CONJ a (CONJ xk (CONJ pp (CONJ cv (CONJ cn
          (CONJ po fib))))))))) in
      LABEL_TAC "b2" (el 1 ths) THEN LABEL_TAC "b3" (el 2 ths)))))))))) THEN
  REMOVE_THEN "fib" (K ALL_TAC) THEN REMOVE_THEN "core" (K ALL_TAC) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cq",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_pow (curve_pic0 (k,l) h) x p)`;
    "ra",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "rq",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) (group_pow (curve_pic0 (k,l) h) x p)`;
    "al",`(abv:A->real) lam`] THEN
  ABBREV_TAC `ap = (abv:A->real) (ring_of_num k p)` THEN
  POP_ASSUM(LABEL_TAC "apdef") THEN
  SUBGOAL_THEN `max (ap * ra pow 2) (ra pow p) < ap * ra`
   (LABEL_TAC "mlt") THENL
   [SUBGOAL_THEN `al < &1` (LABEL_TAC "al1") THENL
     [MP_TAC(SPECL [`p - 1`; `al:real`] REAL_POW_LE_1) THEN
      USE_THEN "lamp" SUBST1_TAC THEN USE_THEN "pp1" MP_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ra pow 2 < ra` (LABEL_TAC "sq") THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(SPECL [`ra:real`; `ra:real`; `&1`] REAL_LT_LMUL) THEN
      REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "rpos" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rlt" MP_TAC THEN USE_THEN "al1" MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ra pow p = ra * ra pow (p - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      USE_THEN "p2" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`p - 1`; `ra:real`; `al:real`] REAL_POW_LT2) THEN
    ANTS_TAC THENL
     [USE_THEN "ra0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rlt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "p2" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "lamp" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "pw") THEN
    MP_TAC(SPECL [`ra:real`; `ra pow (p - 1)`; `ap:real`] REAL_LT_LMUL) THEN
    MP_TAC(SPECL [`ap:real`; `ra pow 2`; `ra:real`] REAL_LT_LMUL) THEN
    USE_THEN "rpos" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pp0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pw" (fun th -> REWRITE_TAC[th]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (abv:A->real)
              (ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j))) <
            ap * ra`
   (LABEL_TAC "dlt") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "b3" (fun b3 ->
      MP_TAC(MATCH_MP b3 jl))) THEN
    USE_THEN "b2" MP_TAC THEN USE_THEN "mlt" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "dlt" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ring_mul k (ring_of_num k p) ((ca:num->A) j) IN ring_carrier k /\
            ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j)) IN
            ring_carrier k /\
            (abv:A->real) (ring_mul k (ring_of_num k p) (ca j)) =
            ap * abv (ca j) /\
            ring_add k (ring_mul k (ring_of_num k p) (ca j))
              (ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j))) =
            cq j`
   (LABEL_TAC "dec") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "ka" (fun ka ->
     USE_THEN "kq" (fun kq -> USE_THEN "pk" (fun pk -> USE_THEN "av" (fun av ->
      USE_THEN "apdef" (fun ad ->
       let ak = MATCH_MP ka jl and qk = MATCH_MP kq jl in
       let pak = MATCH_MP RING_MUL (CONJ pk ak) in
       REWRITE_TAC[pak; MATCH_MP RING_SUB (CONJ qk pak);
                   MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av (CONJ pk ak)); ad;
                   MATCH_MP
                    (RING_RULE
                      `!r x y:A. ring_add r y (ring_sub r x y) = x`)
                    (CONJ qk pak)]))))));
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ap` (LABEL_TAC "ap0") THENL
   [USE_THEN "pp0" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "dec" (fun dec -> USE_THEN "na"
     (fun na ->
      let ds = CONJUNCTS(MATCH_MP dec jl) in
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(el 3 ds)] THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
        (CONJ na (CONJ (el 0 ds) (el 1 ds)))) THEN
      REWRITE_TAC[el 2 ds]))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "dlt" (fun dl -> USE_THEN "rab"
     (fun rab -> MP_TAC(MATCH_MP dl jl) THEN
      MP_TAC(SPECL [`ap:real`; `(abv:A->real) (ca (j:num))`; `ra:real`]
        REAL_LE_LMUL) THEN
      REWRITE_TAC[MATCH_MP rab jl]))) THEN
    USE_THEN "ap0" (fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    USE_THEN "rmax" (DISJ_CASES_THEN2 MP_TAC
     (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "il")
        (LABEL_TAC "ri")))) THENL
     [USE_THEN "rpos" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "il" (fun il -> USE_THEN "dec" (fun dec -> USE_THEN "na"
     (fun na -> USE_THEN "dlt" (fun dl -> USE_THEN "rqb" (fun rqb ->
      USE_THEN "ri" (fun ri ->
       let ds = CONJUNCTS(MATCH_MP dec il) in
       MP_TAC(MATCH_MP rqb il) THEN
       MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT
        (CONJ na (CONJ (el 0 ds) (CONJ (el 1 ds)
          (EQ_MP (AP_TERM
             (mk_comb(`(<):real->real->bool`,lhand(concl(MATCH_MP dl il))))
             (TRANS (AP_TERM `( * ) (ap:real)` ri) (SYM(el 2 ds))))
            (MATCH_MP dl il)))))) THEN
       REWRITE_TAC[el 3 ds; el 2 ds; SYM ri])))))) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th power map in characteristic p: it commutes with subtraction, and *)
(* it is injective on an integral domain.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_FRESHMAN_PRIME_SUB = prove
 (`!(r:A ring) p x y.
        prime p /\ ring_of_num r p = ring_0 r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_pow r (ring_sub r x y) p =
            ring_sub r (ring_pow r x p) (ring_pow r y p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp pz xc yc" THEN
  USE_THEN "xc" (fun xc -> USE_THEN "yc" (fun yc ->
    LABEL_TAC "dc" (MATCH_MP RING_SUB (CONJ xc yc)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_sub r x y:A`; `y:A`]
    RING_FRESHMAN_PRIME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "xc" (fun xc -> USE_THEN "yc" (fun yc ->
    REWRITE_TAC[MATCH_MP
     (RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`)
     (CONJ xc yc)])) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  USE_THEN "xc" (fun xc -> USE_THEN "yc" (fun yc -> USE_THEN "dc" (fun dc ->
    REWRITE_TAC[MATCH_MP RING_EQ_SUB_LADD
     (CONJ (ISPEC `p:num` (MATCH_MP RING_POW dc))
       (CONJ (ISPEC `p:num` (MATCH_MP RING_POW xc))
             (ISPEC `p:num` (MATCH_MP RING_POW yc))))]))));;

let INTEGRAL_DOMAIN_FROBENIUS_INJECTIVE = prove
 (`!(r:A ring) p x y.
        integral_domain r /\ prime p /\ ring_of_num r p = ring_0 r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_pow r x p = ring_pow r y p
        ==> x = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom pp pz xc yc eq" THEN
  USE_THEN "xc" (fun xc -> USE_THEN "yc" (fun yc ->
    LABEL_TAC "dc" (MATCH_MP RING_SUB (CONJ xc yc)) THEN
    REWRITE_TAC[GSYM(MATCH_MP RING_SUB_EQ_0 (CONJ xc yc))])) THEN
  USE_THEN "dom" (fun dom -> USE_THEN "dc" (fun dc ->
    MP_TAC(ISPEC `p:num` (MATCH_MP INTEGRAL_DOMAIN_POW_EQ_0
      (CONJ dom dc))))) THEN
  USE_THEN "pp" (fun pp -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ pp]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "pp" (fun pp -> USE_THEN "pz" (fun pz -> USE_THEN "xc" (fun xc ->
   USE_THEN "yc" (fun yc ->
    REWRITE_TAC[MATCH_MP RING_FRESHMAN_PRIME_SUB
      (CONJ pp (CONJ pz (CONJ xc yc)))])))) THEN
  USE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC RING_POW THEN USE_THEN "yc" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The polar part of a function g of vsp at ys j, as a statement about g     *)
(* itself: pol j g / u j - g is regular at ys j.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_POLAR_FORM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> !j g. j < t /\ g IN vsp
               ==> ring_sub fb
                    (ring_mul fb
                      (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (ys j) (ring_mul fb (r1 (ts j)) g))
                      (ring_inv fb (r1 (ts j)))) g IN ys j`,
  let lemma = prove
   (`!(r:C ring) u ui a g.
        u IN ring_carrier r /\ ui IN ring_carrier r /\
        a IN ring_carrier r /\ g IN ring_carrier r /\
        ring_mul r u ui = ring_1 r
        ==> ring_sub r (ring_mul r a ui) g =
            ring_mul r ui (ring_sub r a (ring_mul r u g))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",7; "feb",8; "fj",11] THEN
    LABEL_TAC "degb" (el 6 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS (CONJ c a)))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "vsub" (el 0 ths) THEN LABEL_TAC "vpol" (el 8 ths)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evk" (el 7 ths) THEN
    LABEL_TAC "evp" (el 8 ths) THEN
    LABEL_TAC "evs" (MATCH_MP CURVE_COVER_RESIDUE_EVAL_SUB th)) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `g:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl") (LABEL_TAC "gv")) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    let cs = CONJUNCTS(MATCH_MP fj jl) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i cs))
     ["pj",0; "uo",3; "ysub",5; "uc",6; "un",7; "uy",8])) THEN
  USE_THEN "gv" (fun gv -> USE_THEN "vsub" (fun vs ->
    LABEL_TAC "gc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] vs) gv))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "gv" (fun gv -> USE_THEN "vpol" (fun vp ->
    LABEL_TAC "wy" (MATCH_MP vp (CONJ gv jl))))) THEN
  ABBREV_TAC
   `a = curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
          ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) g)` THEN
  POP_ASSUM(LABEL_TAC "adef") THEN
  SUBGOAL_THEN `(a:C) IN IMAGE (s:A->C) v` (LABEL_TAC "ak") THENL
   [USE_THEN "adef" (SUBST1_TAC o SYM) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "ak" (fun ak -> USE_THEN "kcs" (fun ks -> USE_THEN "pj" (fun pj ->
   USE_THEN "evp" (fun ev ->
    let th = MATCH_MP (el 0 (CONJUNCTS(MATCH_MP ev pj))) ak in
    LABEL_TAC "ac" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] ks) ak) THEN
    LABEL_TAC "ay" (CONJUNCT1 th) THEN LABEL_TAC "ae" (CONJUNCT2 th))))) THEN
  ABBREV_TAC `dl = ring_sub fb (a:C) (ring_mul fb ((r1:B->C) (ts (j:num))) g)`
  THEN POP_ASSUM(LABEL_TAC "ddef") THEN
  SUBGOAL_THEN
   `(dl:C) IN (ys:num->C->bool) j /\
    curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I (ys j) dl =
    ring_0 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "dy") (LABEL_TAC "de")) THENL
   [USE_THEN "ddef" (SUBST1_TAC o SYM) THEN
    USE_THEN "pj" (fun pj -> USE_THEN "ay" (fun ay -> USE_THEN "wy" (fun wy ->
     USE_THEN "evs" (fun es ->
      REWRITE_TAC[MATCH_MP es (CONJ pj (CONJ ay wy))])))) THEN
    USE_THEN "ae" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "adef" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "ac" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fb ((r1:B->C) (ts (j:num))) IN ring_carrier fb /\
    ~(ring_inv fb (r1 (ts j)) = ring_0 fb) /\
    ring_mul fb (r1 (ts j)) (ring_inv fb (r1 (ts j))) = ring_1 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "ic") (CONJUNCTS_THEN2 (LABEL_TAC "inz")
     (LABEL_TAC "uui"))) THENL
   [USE_THEN "ffb" (fun ff -> USE_THEN "uc" (fun uc -> USE_THEN "un" (fun un ->
      REWRITE_TAC[MATCH_MP RING_INV uc;
                  MATCH_MP FIELD_INV_EQ_0 (CONJ ff uc); un;
                  MATCH_MP FIELD_MUL_RINV (CONJ ff (CONJ uc un))])));
    ALL_TAC] THEN
  USE_THEN "uc" (fun uc -> USE_THEN "ic" (fun ic -> USE_THEN "ac" (fun ac ->
   USE_THEN "gc" (fun gc -> USE_THEN "uui" (fun uui ->
    REWRITE_TAC[MATCH_MP lemma
      (CONJ uc (CONJ ic (CONJ ac (CONJ gc uui))))]))))) THEN
  USE_THEN "ddef" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dy" (fun dy -> USE_THEN "ysub" (fun ys ->
    LABEL_TAC "dc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET]
      (MATCH_MP SUBRING_OF_IMP_SUBSET ys)) dy))) THEN
  ASM_CASES_TAC `dl = ring_0 (fb:C ring)` THENL
   [POP_ASSUM SUBST1_TAC THEN
    USE_THEN "ic" (fun ic -> REWRITE_TAC[MATCH_MP RING_MUL_RZERO ic]) THEN
    USE_THEN "pj" (fun pj -> ACCEPT_TAC(el 4 (CONJUNCTS
      (MATCH_MP CURVE_PLACE_IMP pj))));
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "dn") THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) j`;
    `ring_mul fb (ring_inv fb ((r1:B->C) (ts (j:num)))) dl`]
   CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ic" (fun ic -> USE_THEN "dc" (fun dc ->
    REWRITE_TAC[MATCH_MP RING_MUL (CONJ ic dc)])) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) j`; `ring_inv fb ((r1:B->C) (ts (j:num)))`; `dl:C`]
   CURVE_ORD_MUL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "pj" (fun pj -> USE_THEN "uc" (fun uc ->
    REWRITE_TAC[MATCH_MP CURVE_ORD_INV (CONJ pj uc)])) THEN
  USE_THEN "uo" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) j`; `dl:C`] CURVE_EVAL_EQ_0) THEN
  USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "de" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation of polar parts in characteristic p. Let ef be a function on  *)
(* the residue curve, regular off the ys j, with the polar part              *)
(* pol j g' / u j + (pol j g)^p / u j^p at every ys j, for two functions     *)
(* g, g' of vsp. Then ef - g^p - g' is a constant.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_POLAR_CANCELLATION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp p ef g g'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp /\
     prime p /\ ring_char fb = p /\
     ef IN ring_carrier fb /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN IMAGE ys {j | j < t})
          ==> &0 <= curve_ord fb y ef) /\
     g IN vsp /\ g' IN vsp /\
     (!j. j < t
          ==> ?rg. rg IN ys j /\
                   ef =
                   ring_add fb rg
                    (ring_add fb
                      (ring_mul fb
                        (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           (ys j) (ring_mul fb (r1 (ts j)) g'))
                        (ring_inv fb (r1 (ts j))))
                      (ring_mul fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (ys j) (ring_mul fb (r1 (ts j)) g)) p)
                        (ring_pow fb (ring_inv fb (r1 (ts j))) p))))
     ==> ring_sub fb (ring_sub fb ef (ring_pow fb g p)) g' IN IMAGE s v`,
  let lemma1 = prove
   (`!(r:C ring) rg bu xx tp gg gp.
        rg IN ring_carrier r /\ bu IN ring_carrier r /\
        xx IN ring_carrier r /\ tp IN ring_carrier r /\
        gg IN ring_carrier r /\ gp IN ring_carrier r /\
        gp = ring_sub r xx tp
        ==> ring_sub r (ring_sub r (ring_add r rg (ring_add r bu xx)) gp) gg =
            ring_add r (ring_add r rg tp) (ring_sub r bu gg)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(r:C ring) x g.
        x IN ring_carrier r /\ g IN ring_carrier r
        ==> ring_sub r x (ring_sub r x g) = g`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov dat vdef pp chp efc ereg gv gv' pol" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    LABEL_TAC "ffb" (el 7 ths) THEN LABEL_TAC "fj" (el 11 ths))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let hyp = CONJ c (CONJ a d) in
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS hyp) in
    LABEL_TAC "vsub" (el 0 ths) THEN LABEL_TAC "vmo" (el 6 ths) THEN
    LABEL_TAC "pf" (MATCH_MP CURVE_COVER_DATUM_POLAR_FORM hyp)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evk" (el 7 ths) THEN
    LABEL_TAC "rconst" (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th)) THEN
  USE_THEN "chp" (fun th -> LABEL_TAC "pz"
    (REWRITE_RULE[th] (ISPEC `fb:C ring` RING_OF_NUM_CHAR))) THEN
  USE_THEN "vsub" (fun vs ->
    let sb = GEN_REWRITE_RULE I [SUBSET] vs in
    USE_THEN "gv" (fun gv -> LABEL_TAC "gc" (MATCH_MP sb gv)) THEN
    USE_THEN "gv'" (fun gv -> LABEL_TAC "gc'" (MATCH_MP sb gv))) THEN
  USE_THEN "gc" (fun gc ->
    LABEL_TAC "gpc" (ISPEC `p:num` (MATCH_MP RING_POW gc))) THEN
  SUBGOAL_THEN
   `!x w. x IN vsp /\
          curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w /\
          ~(w IN IMAGE (ys:num->C->bool) {j | j < t})
          ==> (x:C) IN w`
   (LABEL_TAC "vin") THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `w:C->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (CONJUNCTS_THEN2
     (LABEL_TAC "pw") (LABEL_TAC "nw"))) THEN
    ASM_CASES_TAC `x = ring_0 (fb:C ring)` THENL
     [POP_ASSUM SUBST1_TAC THEN USE_THEN "pw" (fun pw ->
        ACCEPT_TAC(el 4 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP pw))));
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "xn") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `w:C->bool`; `x:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xv" (fun xv -> USE_THEN "vsub" (fun vs ->
      REWRITE_TAC[MATCH_MP (GEN_REWRITE_RULE I [SUBSET] vs) xv])) THEN
    USE_THEN "xv" (fun xv -> USE_THEN "xn" (fun xn -> USE_THEN "pw" (fun pw ->
     USE_THEN "vmo" (fun vm ->
      MP_TAC(MATCH_MP vm (CONJ xv (CONJ xn pw))))))) THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "rconst" (MP_TAC o SPEC
   `ring_sub fb (ring_sub fb ef (ring_pow fb g p)) (g':C)`) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_THEN(LABEL_TAC "py") THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `ring_sub fb (ring_sub fb ef (ring_pow fb g p)) (g':C)`]
   CURVE_PLACE_ORD_NONNEG) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "py" (fun th -> LABEL_TAC "ysub" (el 2 (CONJUNCTS
    (MATCH_MP CURVE_PLACE_IMP th)))) THEN
  ASM_CASES_TAC `(y:C->bool) IN IMAGE (ys:num->C->bool) {j | j < t}` THENL
   [ALL_TAC;
    POP_ASSUM(LABEL_TAC "ny") THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    USE_THEN "ysub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN
      USE_THEN "ysub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `y:C->bool`; `ef:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "efc" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "ereg" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBRING_POW THEN
        USE_THEN "ysub" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "vin" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "vin" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]] THEN
  POP_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
   (LABEL_TAC "jl"))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
    X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
      (LABEL_TAC "efeq")) (MATCH_MP pol jl))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    LABEL_TAC "uc" (el 6 (CONJUNCTS(MATCH_MP fj jl))))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "pf" (fun pf -> USE_THEN "gv" (fun gv ->
   USE_THEN "gv'" (fun gv' ->
    LABEL_TAC "ty" (MATCH_MP pf (CONJ jl gv)) THEN
    LABEL_TAC "ty'" (MATCH_MP pf (CONJ jl gv')))))) THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) g) IN
    ring_carrier fb /\
    curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) g') IN
    ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "ac") (LABEL_TAC "bc")) THENL
   [CONJ_TAC THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "uc" (fun uc -> LABEL_TAC "ic" (MATCH_MP RING_INV uc)) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) g)`;
    "cb",`curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) g')`;
    "ui",`ring_inv fb ((r1:B->C) (ts (j:num)))`] THEN
  SUBGOAL_THEN
   `ring_pow fb (g:C) p =
    ring_sub fb (ring_mul fb (ring_pow fb ca p) (ring_pow fb ui p))
                (ring_pow fb (ring_sub fb (ring_mul fb ca ui) g) p)`
   (LABEL_TAC "fro") THENL
   [USE_THEN "ac" (fun ac -> USE_THEN "ic" (fun ic -> USE_THEN "gc" (fun gc ->
     USE_THEN "pp" (fun pp -> USE_THEN "pz" (fun pz ->
      let xc = MATCH_MP RING_MUL (CONJ ac ic) in
      let tc = MATCH_MP RING_SUB (CONJ xc gc) in
      REWRITE_TAC[GSYM(MATCH_MP RING_MUL_POW (CONJ ac ic));
                  GSYM(MATCH_MP RING_FRESHMAN_PRIME_SUB
                    (CONJ pp (CONJ pz (CONJ xc tc))));
                  MATCH_MP lemma2 (CONJ xc gc)])))));
    ALL_TAC] THEN
  USE_THEN "efeq" SUBST1_TAC THEN
  USE_THEN "ac" (fun ac -> USE_THEN "bc" (fun bc -> USE_THEN "ic" (fun ic ->
   USE_THEN "gc" (fun gc -> USE_THEN "gc'" (fun gc' -> USE_THEN "gpc"
    (fun gpc -> USE_THEN "fro" (fun fro -> USE_THEN "rgy" (fun rgy ->
     USE_THEN "ysub" (fun ysub ->
      let rgc = MATCH_MP (GEN_REWRITE_RULE I [SUBSET]
                  (MATCH_MP SUBRING_OF_IMP_SUBSET ysub)) rgy in
      let buc = MATCH_MP RING_MUL (CONJ bc ic) in
      let xxc = MATCH_MP RING_MUL
                 (CONJ (ISPEC `p:num` (MATCH_MP RING_POW ac))
                       (ISPEC `p:num` (MATCH_MP RING_POW ic))) in
      let tpc = ISPEC `p:num` (MATCH_MP RING_POW
                 (MATCH_MP RING_SUB (CONJ (MATCH_MP RING_MUL (CONJ ac ic))
                    gc))) in
      REWRITE_TAC[MATCH_MP lemma1
        (CONJ rgc (CONJ buc (CONJ xxc (CONJ tpc (CONJ gc' (CONJ gpc
           fro))))))]))))))))) THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN
  USE_THEN "ysub" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ty'" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN
  USE_THEN "ysub" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rgy" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The constants of the residue curve have n-th roots.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_CONSTANT_ROOT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !n a. ~(n = 0) /\ a IN IMAGE s v
               ==> ?b. b IN IMAGE s v /\ ring_pow fb b n = a`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "acb" (el 9 ths) THEN LABEL_TAC "carb" (el 10 ths)) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `a:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn") (LABEL_TAC "ak")) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `a:C`; `n:num`]
   ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  USE_THEN "carb" (fun th -> REWRITE_TAC[th; RING_POW_SUBFIELD_GENERATED]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A function e1 on the residue curve, regular off the ys j, that takes one  *)
(* value at all the nodes and has at every ys j a polar part af j / u j^p    *)
(* alone (af j a constant; characteristic p, genus 0) is a constant: it is   *)
(* the p-th power of a function of vsp, whose values at the nodes agree.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FROBENIUS_POWER_CONSTANT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p e1 c2 af.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\ e1 IN ring_carrier fb /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN IMAGE ys {j | j < t})
          ==> &0 <= curve_ord fb y e1) /\
     (!e. e < m
          ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) e1 =
              c2) /\
     (!j. j < t
          ==> af j IN IMAGE s v /\
              ?rg. rg IN ys j /\
                   e1 =
                   ring_add fb rg
                    (ring_add fb
                      (ring_mul fb (ring_0 fb) (ring_inv fb (r1 (ts j))))
                      (ring_mul fb (af j)
                        (ring_pow fb (ring_inv fb (r1 (ts j))) p))))
     ==> e1 IN IMAGE s v`,
  let lemma = prove
   (`!(r:C ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                      ==> ring_add r x (ring_sub r y x) = y`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp chp e1c ereg c2e pol" THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "feb",1; "carb",3; "degb",6; "tm",7; "xf",15])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let hyp = CONJ c (CONJ a d) in
    let ls = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS hyp)
    and ns = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_NODE_VALUE_FACTS hyp)
    and ps = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_POLAR_FACTS hyp) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     ["vsub",el 0 ls; "zv",el 1 ls; "vadd",el 3 ls; "vnode",el 7 ls;
      "kwv",el 0 ns; "vsb",el 1 ns; "esub",el 4 ns; "ecst",el 5 ns;
      "pcst",el 3 ps;
      "ez",MATCH_MP CURVE_COVER_DATUM_NODE_VALUES_EQ_0 hyp]))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["kcs",0; "kz",1; "evk",7] THEN
    LABEL_TAC "root" (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT_ROOT th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "vdef" (fun d ->
    LABEL_TAC "pex" (CONJUNCT1(REWRITE_RULE[d]
      (MATCH_MP CURVE_COVER_POLAR_PARTS (CONJ c (CONJ g a))))))))) THEN
  USE_THEN "chp" (fun th -> LABEL_TAC "pz"
    (REWRITE_RULE[th] (ISPEC `fb:C ring` RING_OF_NUM_CHAR))) THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "pn" (MATCH_MP PRIME_IMP_NZ th)) THEN
  SUBGOAL_THEN `0 < m` (LABEL_TAC "m0") THENL
   [USE_THEN "tm" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?al. !j. j < t
             ==> (al:num->C) j IN IMAGE (s:A->C) v /\
                 ring_pow fb (al j) p = af j`
   (X_CHOOSE_THEN `al:num->C` (LABEL_TAC "alf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pol" (fun pol ->
      USE_THEN "pn" (fun pn -> USE_THEN "root" (fun rt ->
        ACCEPT_TAC(MATCH_MP rt (CONJ pn (CONJUNCT1(MATCH_MP pol jl))))))));
    ALL_TAC] THEN
  USE_THEN "pex" (MP_TAC o SPEC `al:num->C`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "alf" (fun alf ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP alf jl))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 (LABEL_TAC "gv")
   (LABEL_TAC "gp"))) THEN
  USE_THEN "gv" (fun gv -> USE_THEN "vsub" (fun vs ->
    LABEL_TAC "gc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] vs) gv))) THEN
  USE_THEN "gc" (fun gc ->
    LABEL_TAC "gpc" (ISPEC `p:num` (MATCH_MP RING_POW gc))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `vsp:C->bool`; `p:num`; `e1:C`; `g:C`; `ring_0 fb:C`]
   CURVE_COVER_POLAR_CANCELLATION) THEN
  ANTS_TAC THENL
   [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "kz" (fun kz -> USE_THEN "pcst"
     (fun pc -> REWRITE_TAC[MATCH_MP pc (CONJ jl kz)]))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "gp" (fun gp -> USE_THEN "alf"
     (fun alf -> REWRITE_TAC[MATCH_MP gp jl;
                             CONJUNCT2(MATCH_MP alf jl)]))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP pol jl))));
    ALL_TAC] THEN
  USE_THEN "e1c" (fun ec -> USE_THEN "gpc" (fun gpc ->
    REWRITE_TAC[MATCH_MP RING_SUB_RZERO (MATCH_MP RING_SUB (CONJ ec gpc))]))
  THEN DISCH_THEN(LABEL_TAC "gam") THEN
  USE_THEN "pn" (fun pn -> USE_THEN "gam" (fun gam -> USE_THEN "root"
   (fun rt -> X_CHOOSE_THEN `kp:C` (CONJUNCTS_THEN2 (LABEL_TAC "kk")
      (LABEL_TAC "kpw")) (MATCH_MP rt (CONJ pn gam))))) THEN
  USE_THEN "kk" (fun kk -> USE_THEN "kcs" (fun ks -> USE_THEN "kwv" (fun kw ->
    LABEL_TAC "kc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] ks) kk) THEN
    LABEL_TAC "kv" (MATCH_MP kw kk)))) THEN
  SUBGOAL_THEN `ring_add fb (g:C) kp IN vsp` (LABEL_TAC "hv") THENL
   [USE_THEN "vadd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(e1:C) = ring_pow fb (ring_add fb g kp) p`
   (LABEL_TAC "e1eq") THENL
   [USE_THEN "pp" (fun pp -> USE_THEN "pz" (fun pz -> USE_THEN "gc" (fun gc ->
     USE_THEN "kc" (fun kc ->
      REWRITE_TAC[MATCH_MP RING_FRESHMAN_PRIME
        (CONJ pp (CONJ pz (CONJ gc kc)))])))) THEN
    USE_THEN "kpw" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC lemma THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `h1 = ring_add fb (g:C) kp` THEN POP_ASSUM(K ALL_TAC) THEN
  USE_THEN "hv" (fun hv -> USE_THEN "vsub" (fun vs ->
    LABEL_TAC "hc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] vs) hv))) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> ring_pow fb
             (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e) h1) p = (c2:C)`
   (LABEL_TAC "hn") THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "c2e" (fun ce ->
      SUBST1_TAC(SYM(MATCH_MP ce le)))) THEN
    USE_THEN "e1eq" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `h1:C`; `p:num`] CURVE_EVAL_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "feb" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "le" (fun le -> USE_THEN "xf" (fun xf -> USE_THEN "degb"
     (fun dg -> USE_THEN "hv" (fun hv -> USE_THEN "vnode" (fun vn ->
      let pl = CONJUNCT1(MATCH_MP xf le) in
      REWRITE_TAC[pl; MATCH_MP dg pl; MATCH_MP vn (CONJ hv le)])))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((xs:num->C->bool) e) h1 =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs 0) h1`
   (LABEL_TAC "heq") THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_FROBENIUS_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`fb:C ring`; `p:num`] THEN
    USE_THEN "ffb" (fun ff ->
      REWRITE_TAC[MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN ff]) THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "le" (fun le -> USE_THEN "m0" (fun m0 -> USE_THEN "hn" (fun hn ->
      REWRITE_TAC[MATCH_MP hn le; MATCH_MP hn m0]))) THEN
    CONJ_TAC THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `kq = curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           ((xs:num->C->bool) 0) (h1:C)` THEN
  POP_ASSUM(LABEL_TAC "kqdef") THEN
  SUBGOAL_THEN `(kq:C) IN IMAGE (s:A->C) v` (LABEL_TAC "kqk") THENL
   [USE_THEN "kqdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "kqk" (fun kk -> USE_THEN "kcs" (fun ks -> USE_THEN "kwv" (fun kw ->
    LABEL_TAC "kqc" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] ks) kk) THEN
    LABEL_TAC "kqv" (MATCH_MP kw kk)))) THEN
  SUBGOAL_THEN `(h1:C) = kq` (LABEL_TAC "hk") THENL
   [USE_THEN "hc" (fun hc -> USE_THEN "kqc" (fun kc ->
      REWRITE_TAC[GSYM(MATCH_MP RING_SUB_EQ_0 (CONJ hc kc))])) THEN
    USE_THEN "ez" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "vsb" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "hv" (fun hv -> USE_THEN "kqv" (fun kv ->
     USE_THEN "esub" (fun es ->
      REWRITE_TAC[MATCH_MP es (CONJ le (CONJ hv kv))])))) THEN
    USE_THEN "le" (fun le -> USE_THEN "kqk" (fun kk -> USE_THEN "ecst"
     (fun ec -> REWRITE_TAC[MATCH_MP ec (CONJ le kk)]))) THEN
    USE_THEN "le" (fun le -> USE_THEN "heq" (fun he ->
      REWRITE_TAC[MATCH_MP he le])) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "kqc" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "e1eq" SUBST1_TAC THEN USE_THEN "hk" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `kq:C`; `p:num`]
   RING_POW) THEN
  USE_THEN "carb" (fun th -> REWRITE_TAC[th; RING_POW_SUBFIELD_GENERATED]) THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "kqk" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The large levels: for x in K0 with abv lam < rho(x),                      *)
(*    rho(x^p) = rho(x)^p.                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_LEVEL_LARGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x.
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
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ abv lam < curve_cover_k0_radius
            (k,l) h abv (dom1,pm1) (t,ys,ts) (x)
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (group_pow
         (curve_pic0 (k,l) h) (x) p) = curve_cover_k0_radius (k,l) h abv
         (dom1,pm1) (t,ys,ts) (x) pow p`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base xk rgt" THEN
  MATCH_MP_TAC(REAL_ARITH `(x:real) <= y /\ ~(x < y) ==> x = y`) THEN
  REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE; CURVE_COVER_K0_RADIUS_LT] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "av",2; "ub",3; "ch1",4; "fk",10; "fj",11])) THEN
  USE_THEN "ch1" (fun ch -> USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
    let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP ch)) in
    LABEL_TAC "sker" (el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "vk" (el 13 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "evp" (el 8 (CONJUNCTS
      (MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th))) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    USE_THEN "xk" (fun xk -> USE_THEN "mk" (fun mk -> USE_THEN "pp" (fun pp ->
     USE_THEN "pp1" (fun pp1 ->
      let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk))
      and fm = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk)) in
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["na",el 0 fx; "ka",el 1 fx; "ra0",el 2 fx; "ra1",el 3 fx;
        "rab",el 4 fx; "kq",el 1 fm;
        "chp",EQ_MP (SYM(MATCH_MP CURVE_COVER_RESIDUE_CHAR (CONJ c pp)))
                pp1;
        "core",MATCH_MP CURVE_COVER_K0_POW_COORDINATES
                 (hyp (CONJ xk pp))]))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(LABEL_TAC "rmax" o CONJUNCT2 o CONJUNCT2) THEN
  LABEL_TAC "pk" (ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  USE_THEN "av" (fun av -> USE_THEN "lamk" (fun lk ->
    LABEL_TAC "al0" (MATCH_MP ABSOLUTE_VALUE_POS (CONJ av lk)))) THEN
  USE_THEN "core" (DISJ_CASES_THEN2 (LABEL_TAC "zero") MP_TAC) THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    USE_THEN "rgt" MP_TAC THEN USE_THEN "al0" MP_TAC THEN
    USE_THEN "rmax" (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "il")
        SUBST1_TAC))) THENL
     [REAL_ARITH_TAC;
      USE_THEN "il" (fun il -> USE_THEN "zero" (fun z ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP z il)])) THEN
      USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `e1:C` (X_CHOOSE_THEN `c2:C`
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
    (CONJUNCTS_THEN2 (LABEL_TAC "e1c") (CONJUNCTS_THEN2 (LABEL_TAC "ereg")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2k") (CONJUNCTS_THEN2 (LABEL_TAC "c2e")
      (CONJUNCTS_THEN2 (LABEL_TAC "pole") (LABEL_TAC "fib"))))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "pp" (fun pp -> USE_THEN "cv" (fun cv ->
    USE_THEN "cn" (fun cn -> USE_THEN "pole" (fun po -> USE_THEN "fib"
     (fun fib ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_POW_LEVEL_BOUNDS
       (CONJ c (CONJ g (CONJ a (CONJ xk (CONJ pp (CONJ cv (CONJ cn
          (CONJ po fib))))))))) in
      LABEL_TAC "b1" (el 0 ths) THEN LABEL_TAC "b2" (el 1 ths) THEN
      LABEL_TAC "b3" (el 2 ths)))))))))) THEN
  REMOVE_THEN "core" (K ALL_TAC) THEN
  USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk cv))) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cq",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_pow (curve_pic0 (k,l) h) x p)`;
    "ra",`curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "al",`(abv:A->real) lam`] THEN
  ABBREV_TAC `ap = (abv:A->real) (ring_of_num k p)` THEN
  POP_ASSUM(LABEL_TAC "apdef") THEN
  SUBGOAL_THEN `&0 < ra /\ &0 <= ap` (CONJUNCTS_THEN2 (LABEL_TAC "rpos")
   (LABEL_TAC "ap0")) THENL
   [USE_THEN "rgt" MP_TAC THEN USE_THEN "al0" MP_TAC THEN
    USE_THEN "pp0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ap * ra < ra pow p /\ ap * ra pow 2 <= ap * ra`
   (CONJUNCTS_THEN2 (LABEL_TAC "big") (LABEL_TAC "sq")) THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `ra pow p = ra * ra pow (p - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
        USE_THEN "p2" MP_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN
      USE_THEN "rpos" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "lamp" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN
      USE_THEN "al0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rgt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "p2" MP_TAC THEN ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      USE_THEN "ap0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      USE_THEN "ra0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ra1" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) c = ra pow p` (LABEL_TAC "ceq") THENL
   [USE_THEN "b1" MP_TAC THEN USE_THEN "b2" MP_TAC THEN
    USE_THEN "big" MP_TAC THEN USE_THEN "sq" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ring_mul k (ring_of_num k p) ((ca:num->A) j) IN ring_carrier k /\
            ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j)) IN
            ring_carrier k /\
            (abv:A->real) (ring_mul k (ring_of_num k p) (ca j)) =
            ap * abv (ca j) /\
            ring_add k (ring_mul k (ring_of_num k p) (ca j))
              (ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j))) =
            cq j /\
            ap * abv (ca j) <= ap * ra`
   (LABEL_TAC "dec") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "ka" (fun ka ->
     USE_THEN "kq" (fun kq -> USE_THEN "pk" (fun pk -> USE_THEN "av" (fun av ->
      USE_THEN "apdef" (fun ad -> USE_THEN "rab" (fun rab ->
       let ak = MATCH_MP ka jl and qk = MATCH_MP kq jl in
       let pak = MATCH_MP RING_MUL (CONJ pk ak) in
       REWRITE_TAC[pak; MATCH_MP RING_SUB (CONJ qk pak);
                   MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av (CONJ pk ak)); ad;
                   MATCH_MP
                    (RING_RULE
                      `!r x y:A. ring_add r y (ring_sub r x y) = x`)
                    (CONJ qk pak)] THEN
       MATCH_MP_TAC REAL_LE_LMUL THEN
       REWRITE_TAC[MATCH_MP rab jl]))))))) THEN
    USE_THEN "ap0" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN USE_THEN "ra0" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "dec" (fun dec -> USE_THEN "na"
     (fun na -> USE_THEN "b3" (fun b3 ->
      let ds = CONJUNCTS(MATCH_MP dec jl) in
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(el 3 ds)] THEN
      MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
        (CONJ na (CONJ (el 0 ds) (el 1 ds)))) THEN
      REWRITE_TAC[el 2 ds] THEN
      MP_TAC(el 4 ds) THEN MP_TAC(MATCH_MP b3 jl))))) THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "big" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rpp") (LABEL_TAC "blt")) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `p:num`; `e1:C`; `c2:C`;
    `\j:num. (s:A->C)
       (ring_div k (ring_pow k (ring_neg k ((ca:num->A) j)) p) c)`]
   CURVE_COVER_FROBENIUS_POWER_CONSTANT)) THEN
  ANTS_TAC THENL
   [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "fib" (fun fib ->
      let fj = CONJUNCTS(MATCH_MP fib jl) in
      LABEL_TAC "lv" (el 0 fj) THEN LABEL_TAC "tv" (el 1 fj) THEN
      LABEL_TAC "cond" (el 2 fj))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "tv" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "dec" (fun dec -> USE_THEN "rab"
     (fun rab -> USE_THEN "ka" (fun ka -> USE_THEN "kq" (fun kq ->
      USE_THEN "av" (fun av -> USE_THEN "blt" (fun blt ->
       let ds = CONJUNCTS(MATCH_MP dec jl) in
       LABEL_TAC "dk" (el 1 ds) THEN LABEL_TAC "pa" (el 2 ds) THEN
       LABEL_TAC "pb" (el 4 ds) THEN LABEL_TAC "pak" (el 0 ds) THEN
       LABEL_TAC "aj" (MATCH_MP rab jl) THEN
       LABEL_TAC "qj" (MATCH_MP kq jl) THEN
       LABEL_TAC "bj" (MATCH_MP blt jl) THEN
       LABEL_TAC "a0" (MATCH_MP ABSOLUTE_VALUE_POS
         (CONJ av (MATCH_MP ka jl)))))))))) THEN
    SUBGOAL_THEN
     `(abv:A->real)
        (ring_sub k ((cq:num->A) j) (ring_mul k (ring_of_num k p) (ca j))) <
      abv c`
     (LABEL_TAC "dlt") THENL
     [USE_THEN "na" (fun na -> USE_THEN "qj" (fun qj -> USE_THEN "pak"
       (fun pak -> MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE
          (CONJ na (CONJ qj pak)))))) THEN
      USE_THEN "pa" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "bj" MP_TAC THEN USE_THEN "pb" MP_TAC THEN
      USE_THEN "big" MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->C)
        (ring_div k
          (ring_sub k ((cq:num->A) j) (ring_mul k (ring_of_num k p) (ca j)))
          c) = ring_0 fb`
     (LABEL_TAC "sl0") THENL
     [USE_THEN "lv" (fun lv -> USE_THEN "sker" (fun sk ->
        REWRITE_TAC[MATCH_MP sk lv])) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `abv:A->real`;
        `ring_div k
          (ring_sub k ((cq:num->A) j) (ring_mul k (ring_of_num k p) (ca j)))
          c`] ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
      USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "dk"
       (fun dk -> USE_THEN "ck" (fun ck ->
        REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_DIV
          (CONJ fk (CONJ av (CONJ dk ck)))])))) THEN
      SUBGOAL_THEN `&0 < (abv:A->real) c` (fun th ->
        REWRITE_TAC[MATCH_MP REAL_LT_LDIV_EQ th; REAL_MUL_LID]) THENL
       [USE_THEN "ceq" SUBST1_TAC THEN USE_THEN "rpp" ACCEPT_TAC;
        USE_THEN "dlt" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "cond" MP_TAC THEN ANTS_TAC THENL
     [MP_TAC(SPECL [`2`; `(abv:A->real) (ca (j:num))`; `ra:real`]
        REAL_POW_LE2) THEN
      USE_THEN "a0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "aj" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> USE_THEN "ap0" (fun ap0 ->
        MP_TAC(MATCH_MP REAL_LE_LMUL (CONJ ap0 th)))) THEN
      USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sq" MP_TAC THEN USE_THEN "big" MP_TAC THEN REAL_ARITH_TAC;
      USE_THEN "sl0" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "e1k") THEN
  USE_THEN "pole" (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "il")
   MP_TAC)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  USE_THEN "il" (fun il -> USE_THEN "fj" (fun fj -> USE_THEN "evp" (fun ev ->
   USE_THEN "e1k" (fun ek ->
    let cs = CONJUNCTS(MATCH_MP fj il) in
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    REWRITE_TAC[el 5 cs; el 8 cs;
      CONJUNCT1(MATCH_MP (el 0 (CONJUNCTS(MATCH_MP ev (el 0 cs)))) ek)])))));;

(* ------------------------------------------------------------------------- *)
(* The law of the polar parts. Let ef be a function on the residue curve,    *)
(* regular off the ys j, with one value c2 at all the nodes and, at every    *)
(* ys j, the polar part (af j + bf j) / u j + (- af j)^p / u j^p (af j,      *)
(* bf j constants; characteristic p, genus 0). Then the functions hh, hh' of *)
(* vsp with the polar parts af and bf satisfy                                *)
(*    hh'(xs e) = hh(xs e)^p - hh(xs e) + c0  at all the nodes,              *)
(* for one constant c0.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FROBENIUS_POLAR_LAW = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p ef c2 af bf.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\ ef IN ring_carrier fb /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
          ~(y IN IMAGE ys {j | j < t})
          ==> &0 <= curve_ord fb y ef) /\
     c2 IN IMAGE s v /\
     (!e. e < m
          ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) ef =
              c2) /\
     (!j. j < t
          ==> af j IN IMAGE s v /\ bf j IN IMAGE s v /\
              ?rg. rg IN ys j /\
                   ef =
                   ring_add fb rg
                    (ring_add fb
                      (ring_mul fb (ring_add fb (af j) (bf j))
                        (ring_inv fb (r1 (ts j))))
                      (ring_mul fb (ring_pow fb (ring_neg fb (af j)) p)
                        (ring_pow fb (ring_inv fb (r1 (ts j))) p))))
     ==> ?hh hh' c0.
            hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                    (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
            hh' IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                     (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
            c0 IN IMAGE s v /\
            (!j. j < t
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (ys j) (ring_mul fb (r1 (ts j)) hh) = af j /\
                     curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (ys j) (ring_mul fb (r1 (ts j)) hh') = bf j) /\
            (!e. e < m
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xs e) hh' =
                     ring_add fb
                      (ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs e) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           (xs e) hh))
                      c0)`,
  let lemma1 = prove
   (`!(r:C ring) a. a IN ring_carrier r
                    ==> ring_sub r (ring_0 r) (ring_neg r a) = a`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(r:C ring) c2 hp hh hd x gp.
        c2 IN ring_carrier r /\ hp IN ring_carrier r /\
        hh IN ring_carrier r /\ hd IN ring_carrier r /\
        x IN ring_carrier r /\ gp IN ring_carrier r /\
        gp = ring_sub r (ring_0 r) hp /\
        x = ring_sub r (ring_sub r c2 gp) (ring_add r hh hd)
        ==> hd = ring_add r (ring_sub r hp hh) (ring_sub r c2 x)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma3 = prove
   (`!(r:C ring) hh gg.
        hh IN ring_carrier r /\ gg IN ring_carrier r /\
        hh = ring_sub r (ring_0 r) gg
        ==> gg = ring_sub r (ring_0 r) hh`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp chp efc ereg c2k c2e pol" THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "feb",1; "degb",6; "yf",11; "xf",15])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let hyp = CONJ c (CONJ a d) in
    let ls = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS hyp)
    and ns = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_NODE_VALUE_FACTS hyp)
    and ps = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_POLAR_FACTS hyp) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     ["vsub",el 0 ls; "zv",el 1 ls; "vadd",el 3 ls; "vnode",el 7 ls;
      "vsb",el 1 ns; "eadd",el 2 ns; "esub",el 4 ns; "ecst",el 5 ns;
      "padd",el 0 ps; "psub",el 2 ps; "pcst",el 3 ps]))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["kcs",0; "kz",1; "kadd",4; "kneg",5; "evk",7] THEN
    LABEL_TAC "evs" (MATCH_MP CURVE_COVER_RESIDUE_EVAL_SUB th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "vdef" (fun d ->
    LABEL_TAC "pex" (CONJUNCT1(REWRITE_RULE[d]
      (MATCH_MP CURVE_COVER_POLAR_PARTS (CONJ c (CONJ g a))))))))) THEN
  USE_THEN "chp" (fun th -> LABEL_TAC "pz"
    (REWRITE_RULE[th] (ISPEC `fb:C ring` RING_OF_NUM_CHAR))) THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "pn" (MATCH_MP PRIME_IMP_NZ th)) THEN
  USE_THEN "pex" (MP_TAC o SPEC `\j:num. ring_neg fb ((af:num->C) j)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pol" (fun pol ->
      USE_THEN "kneg" (fun kn ->
        ACCEPT_TAC(MATCH_MP kn (CONJUNCT1(MATCH_MP pol jl))))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 (LABEL_TAC "gv")
   (LABEL_TAC "gp"))) THEN
  USE_THEN "pex" (MP_TAC o SPEC `bf:num->C`) THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP pol jl)))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hd:C` (CONJUNCTS_THEN2 (LABEL_TAC "hdv")
   (LABEL_TAC "hdp"))) THEN
  ABBREV_TAC `hh = ring_sub fb (ring_0 fb) (g:C)` THEN
  POP_ASSUM(LABEL_TAC "hhdef") THEN
  SUBGOAL_THEN `(hh:C) IN vsp` (LABEL_TAC "hv") THENL
   [USE_THEN "hhdef" (SUBST1_TAC o SYM) THEN USE_THEN "vsb" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) hh) =
            (af:num->C) j`
   (LABEL_TAC "hp") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "hhdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "zv" (fun zv -> USE_THEN "gv" (fun gv ->
     USE_THEN "psub" (fun ps ->
      REWRITE_TAC[MATCH_MP ps (CONJ jl (CONJ zv gv))])))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "kz" (fun kz -> USE_THEN "pcst"
     (fun pc -> REWRITE_TAC[MATCH_MP pc (CONJ jl kz)]))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "gp" (fun gp ->
      REWRITE_TAC[MATCH_MP gp jl])) THEN
    MATCH_MP_TAC lemma1 THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP pol jl))));
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add fb (hh:C) hd IN vsp` (LABEL_TAC "gv'") THENL
   [USE_THEN "vadd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `vsp:C->bool`; `p:num`; `ef:C`; `g:C`;
    `ring_add fb (hh:C) hd`]
   CURVE_COVER_POLAR_CANCELLATION) THEN
  ANTS_TAC THENL
   [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "hv" (fun hv ->
     USE_THEN "hdv" (fun hdv ->
     USE_THEN "padd" (fun pa ->
      REWRITE_TAC[MATCH_MP pa (CONJ jl (CONJ hv hdv))])))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "hp" (fun hp ->
     USE_THEN "hdp" (fun hdp ->
     USE_THEN "gp" (fun gp ->
      REWRITE_TAC[MATCH_MP hp jl; MATCH_MP hdp jl; MATCH_MP gp jl])))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP pol jl)))));
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gam") THEN
  MAP_EVERY EXISTS_TAC
   [`hh:C`; `hd:C`;
    `ring_sub fb c2
      (ring_sub fb (ring_sub fb (ef:C) (ring_pow fb g p))
                   (ring_add fb hh hd))`] THEN
  USE_THEN "hv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hdv" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ring_sub] THEN
    USE_THEN "kadd" MATCH_MP_TAC THEN
    USE_THEN "c2k" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "kneg" MATCH_MP_TAC THEN USE_THEN "gam" ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "hp" (fun hp ->
      USE_THEN "hdp" (fun hdp ->
        REWRITE_TAC[MATCH_MP hp jl; MATCH_MP hdp jl])));
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
  USE_THEN "le" (fun le -> USE_THEN "xf" (fun xf -> USE_THEN "degb" (fun dg ->
    let pl = CONJUNCT1(MATCH_MP xf le) in
    LABEL_TAC "pe" pl THEN LABEL_TAC "xn" (CONJUNCT2(MATCH_MP xf le)) THEN
    LABEL_TAC "dge" (MATCH_MP dg pl) THEN
    LABEL_TAC "sube" (el 2 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP pl)))))) THEN
  USE_THEN "le" (fun le -> USE_THEN "vnode" (fun vn -> USE_THEN "gv" (fun gv ->
   USE_THEN "gv'" (fun gv' ->
    LABEL_TAC "ge" (MATCH_MP vn (CONJ gv le)) THEN
    LABEL_TAC "g'e" (MATCH_MP vn (CONJ gv' le)))))) THEN
  USE_THEN "sube" (fun sb -> USE_THEN "ge" (fun ge ->
    LABEL_TAC "gpe" (ISPEC `p:num` (MATCH_MP IN_SUBRING_POW (CONJ sb ge)))))
  THEN
  SUBGOAL_THEN `(ef:C) IN (xs:num->C->bool) e` (LABEL_TAC "efe") THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `ef:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pe" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "efc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ereg" MATCH_MP_TAC THEN
    USE_THEN "pe" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "eq")
     (LABEL_TAC "jl"))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP yf jl))))) THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "xn" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `xx = ring_sub fb (ring_sub fb (ef:C) (ring_pow fb g p))
                     (ring_add fb hh hd)` THEN
  POP_ASSUM(LABEL_TAC "xdef") THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xs:num->C->bool) e) (g:C) IN ring_carrier fb /\
    curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xs:num->C->bool) e) (hh:C) IN ring_carrier fb /\
    curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xs:num->C->bool) e) (hd:C) IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "gec") (CONJUNCTS_THEN2 (LABEL_TAC "hec")
     (LABEL_TAC "dec"))) THENL
   [REPEAT CONJ_TAC THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xx:C) =
    ring_sub fb
     (ring_sub fb c2
       (ring_pow fb
         (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            ((xs:num->C->bool) e) g) p))
     (ring_add fb
       (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) hh)
       (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) hd))`
   (LABEL_TAC "xe") THENL
   [USE_THEN "le" (fun le -> USE_THEN "gam" (fun gam -> USE_THEN "ecst"
     (fun ec -> GEN_REWRITE_TAC LAND_CONV
        [SYM(MATCH_MP ec (CONJ le gam))]))) THEN
    USE_THEN "xdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "pe" (fun pe -> USE_THEN "efe" (fun efe -> USE_THEN "gpe"
     (fun gpe -> USE_THEN "g'e" (fun g'e -> USE_THEN "evs" (fun es ->
      let th1 = MATCH_MP es (CONJ pe (CONJ efe gpe)) in
      let th2 = MATCH_MP es (CONJ pe (CONJ (CONJUNCT1 th1) g'e)) in
      REWRITE_TAC[CONJUNCT2 th2; CONJUNCT2 th1]))))) THEN
    USE_THEN "le" (fun le -> USE_THEN "c2e" (fun ce ->
      REWRITE_TAC[MATCH_MP ce le])) THEN
    USE_THEN "le" (fun le -> USE_THEN "hv" (fun hv ->
     USE_THEN "hdv" (fun hdv ->
     USE_THEN "eadd" (fun ea ->
      REWRITE_TAC[MATCH_MP ea (CONJ le (CONJ hv hdv))])))) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `g:C`; `p:num`] CURVE_EVAL_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow fb
     (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((xs:num->C->bool) e) (g:C)) p =
    ring_sub fb (ring_0 fb)
     (ring_pow fb
       (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) hh) p)`
   (LABEL_TAC "gpw") THENL
   [SUBGOAL_THEN
     `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((xs:num->C->bool) e) (g:C) =
      ring_sub fb (ring_0 fb)
       (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) hh)`
     SUBST1_TAC THENL
     [MATCH_MP_TAC lemma3 THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "hhdef" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      USE_THEN "le" (fun le -> USE_THEN "zv" (fun zv ->
       USE_THEN "gv" (fun gv ->
       USE_THEN "esub" (fun es ->
        REWRITE_TAC[MATCH_MP es (CONJ le (CONJ zv gv))])))) THEN
      USE_THEN "le" (fun le -> USE_THEN "kz" (fun kz -> USE_THEN "ecst"
       (fun ec -> REWRITE_TAC[MATCH_MP ec (CONJ le kz)])));
      ALL_TAC] THEN
    USE_THEN "pp" (fun pp -> USE_THEN "pz" (fun pz -> USE_THEN "hec" (fun hc ->
      REWRITE_TAC[MATCH_MP RING_FRESHMAN_PRIME_SUB
        (CONJ pp (CONJ pz (CONJ (ISPEC `fb:C ring` RING_0) hc)))]))) THEN
    REWRITE_TAC[RING_POW_ZERO] THEN
    USE_THEN "pn" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC lemma2 THEN
  EXISTS_TAC
   `ring_pow fb
     (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((xs:num->C->bool) e) (g:C)) p` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "c2k" ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN USE_THEN "hec" ACCEPT_TAC;
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "gam" ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN USE_THEN "gec" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two residues at the level one. For lam, c, not 0, and pn, a, b in k with  *)
(* a / lam, b / lam^p, pn / lam^(p-1), c / lam^p, (b - pn a) / c and         *)
(* (- a)^p / c in v, and the residue -1 of pn / lam^(p-1):                   *)
(*    s (c / lam^p) s ((b - pn a) / c) = s (a / lam) + s (b / lam^p),        *)
(*    s (c / lam^p) s ((- a)^p / c) = (- s (a / lam))^p.                     *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_LEVEL_ONE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r lam pn c a b p.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        1 <= p /\
        lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
        pn IN ring_carrier k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_div k a lam IN v /\
        ring_div k b (ring_pow k lam p) IN v /\
        ring_div k pn (ring_pow k lam (p - 1)) IN v /\
        ring_div k c (ring_pow k lam p) IN v /\
        ring_div k (ring_sub k b (ring_mul k pn a)) c IN v /\
        ring_div k (ring_pow k (ring_neg k a) p) c IN v /\
        s (ring_div k pn (ring_pow k lam (p - 1))) = ring_neg fb (ring_1 fb)
        ==> ring_mul fb (s (ring_div k c (ring_pow k lam p)))
                        (s (ring_div k (ring_sub k b (ring_mul k pn a)) c)) =
            ring_add fb (s (ring_div k a lam))
                        (s (ring_div k b (ring_pow k lam p))) /\
            ring_mul fb (s (ring_div k c (ring_pow k lam p)))
                        (s (ring_div k (ring_pow k (ring_neg k a) p) c)) =
            ring_pow fb (ring_neg fb (s (ring_div k a lam))) p`,
  let fl1 = prove
   (`!(r:A ring) c lp lq lam a b pn.
        field r /\ c IN ring_carrier r /\ lp IN ring_carrier r /\
        lq IN ring_carrier r /\ lam IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ pn IN ring_carrier r /\
        ~(c = ring_0 r) /\ ~(lam = ring_0 r) /\ ~(lq = ring_0 r) /\
        lp = ring_mul r lq lam
        ==> ring_mul r (ring_div r c lp)
                       (ring_div r (ring_sub r b (ring_mul r pn a)) c) =
            ring_sub r (ring_div r b lp)
                       (ring_mul r (ring_div r pn lq) (ring_div r a lam))`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN FIELD_TAC)
  and fl2 = prove
   (`!(r:A ring) c lp x.
        field r /\ c IN ring_carrier r /\ lp IN ring_carrier r /\
        x IN ring_carrier r /\ ~(c = ring_0 r) /\ ~(lp = ring_0 r)
        ==> ring_mul r (ring_div r c lp) (ring_div r x c) = ring_div r x lp`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and fl3 = prove
   (`!(r:C ring) sa sb. sa IN ring_carrier r /\ sb IN ring_carrier r
        ==> ring_sub r sb (ring_mul r (ring_neg r (ring_1 r)) sa) =
            ring_add r sa sb`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs rp p1 lk ln pk ck cn ak bk ya yb yp yc yl yt base" THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "fk"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th)))) THEN
  USE_THEN "vs" (fun th -> LABEL_TAC "vsub"
    (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th)))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "sc" (el 0 ths) THEN LABEL_TAC "s1" (el 1 ths) THEN
    LABEL_TAC "sops" (el 2 ths)))) THEN
  SUBGOAL_THEN
   `(s:A->C) (ring_0 k) = ring_0 fb /\
    (!y. y IN v
         ==> ring_neg k y IN v /\ s (ring_neg k y) = ring_neg fb (s y)) /\
    (!y n. y IN v
           ==> ring_pow k y n IN v /\
               s (ring_pow k y n) = ring_pow fb (s y) n)`
   (CONJUNCTS_THEN2 (LABEL_TAC "s0") (CONJUNCTS_THEN2 (LABEL_TAC "sneg")
     (LABEL_TAC "spow"))) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "vsub" (fun vb -> USE_THEN "sops" (fun so -> USE_THEN "sc"
       (fun sc ->
        let one = MATCH_MP IN_SUBRING_1 vb in
        MP_TAC(CONJUNCT1(MATCH_MP so (CONJ one one))) THEN
        REWRITE_TAC[MATCH_MP RING_SUB_REFL (ISPEC `k:A ring` RING_1);
                    MATCH_MP RING_SUB_REFL
                      (CONJUNCT2(MATCH_MP sc one))])));
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "s0") THEN CONJ_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_THEN(LABEL_TAC "yv") THEN
      USE_THEN "vsub" (fun vb -> USE_THEN "yv" (fun yv -> USE_THEN "sops"
       (fun so -> USE_THEN "sc" (fun sc -> USE_THEN "s0" (fun s0 ->
        let zv = MATCH_MP IN_SUBRING_0 vb in
        let yc = CONJUNCT1(MATCH_MP sc yv) in
        REWRITE_TAC[MATCH_MP IN_SUBRING_NEG (CONJ vb yv)] THEN
        MP_TAC(CONJUNCT1(MATCH_MP so (CONJ zv yv))) THEN
        REWRITE_TAC[MATCH_MP RING_SUB_LZERO yc; s0;
          MATCH_MP RING_SUB_LZERO (CONJUNCT2(MATCH_MP sc yv))])))));
      X_GEN_TAC `y:A` THEN
      REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_THEN(LABEL_TAC "yv") THEN
      INDUCT_TAC THENL
       [REWRITE_TAC[ring_pow] THEN
        USE_THEN "vsub" (fun vb ->
          REWRITE_TAC[MATCH_MP IN_SUBRING_1 vb]) THEN
        USE_THEN "s1" ACCEPT_TAC;
        POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "ihv") (LABEL_TAC "ihs")) THEN
        REWRITE_TAC[ring_pow] THEN
        USE_THEN "vsub" (fun vb -> USE_THEN "yv" (fun yv -> USE_THEN "ihv"
         (fun ihv -> USE_THEN "sops" (fun so ->
          REWRITE_TAC[MATCH_MP IN_SUBRING_MUL (CONJ vb (CONJ yv ihv));
            CONJUNCT2(CONJUNCT2(MATCH_MP so (CONJ yv ihv)))])))) THEN
        USE_THEN "ihs" (fun th -> REWRITE_TAC[th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (lam:A) p IN ring_carrier k /\
    ring_pow k lam (p - 1) IN ring_carrier k /\
    ~(ring_pow k lam p = ring_0 k) /\
    ~(ring_pow k lam (p - 1) = ring_0 k) /\
    ring_pow k lam p = ring_mul k (ring_pow k lam (p - 1)) lam`
   (CONJUNCTS_THEN2 (LABEL_TAC "lpc") (CONJUNCTS_THEN2 (LABEL_TAC "lqc")
     (CONJUNCTS_THEN2 (LABEL_TAC "lpn") (CONJUNCTS_THEN2 (LABEL_TAC "lqn")
       (LABEL_TAC "lpq"))))) THENL
   [USE_THEN "lk" (fun lk -> USE_THEN "fk" (fun fk -> USE_THEN "ln" (fun ln ->
      REWRITE_TAC[MATCH_MP RING_POW lk;
                  MATCH_MP FIELD_POW_EQ_0 (CONJ fk lk); ln]))) THEN
    SUBGOAL_THEN `p = SUC(p - 1)` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [USE_THEN "p1" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    USE_THEN "lk" (fun lk -> REWRITE_TAC[lk; MATCH_MP RING_POW lk]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "yc" (fun yc -> USE_THEN "yl" (fun yl ->
    USE_THEN "sops" (fun so ->
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(MATCH_MP so (CONJ yc yl))))]))) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "ck" (fun ck ->
     USE_THEN "lpc" (fun lpc ->
     USE_THEN "lqc" (fun lqc -> USE_THEN "lk" (fun lk ->
      USE_THEN "ak" (fun ak ->
      USE_THEN "bk" (fun bk -> USE_THEN "pk" (fun pk ->
       USE_THEN "cn" (fun cn ->
       USE_THEN "ln" (fun ln -> USE_THEN "lqn" (fun lqn -> USE_THEN "lpq"
        (fun lpq -> REWRITE_TAC[MATCH_MP fl1
          (CONJ fk (CONJ ck (CONJ lpc (CONJ lqc (CONJ lk (CONJ ak (CONJ bk
            (CONJ pk (CONJ cn (CONJ ln (CONJ lqn
              lpq)))))))))))])))))))))))) THEN
    USE_THEN "vsub" (fun vb -> USE_THEN "ya" (fun ya ->
     USE_THEN "yb" (fun yb ->
     USE_THEN "yp" (fun yp -> USE_THEN "sops" (fun so ->
      USE_THEN "sc" (fun sc ->
      let mv = MATCH_MP IN_SUBRING_MUL (CONJ vb (CONJ yp ya)) in
      REWRITE_TAC[CONJUNCT1(MATCH_MP so (CONJ yb mv));
                  CONJUNCT2(CONJUNCT2(MATCH_MP so (CONJ yp ya)))] THEN
      USE_THEN "base" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC fl3 THEN
      REWRITE_TAC[CONJUNCT2(MATCH_MP sc ya);
                  CONJUNCT2(MATCH_MP sc yb)]))))));
    ALL_TAC] THEN
  USE_THEN "yc" (fun yc -> USE_THEN "yt" (fun yt -> USE_THEN "sops" (fun so ->
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(MATCH_MP so (CONJ yc yt))))]))) THEN
  USE_THEN "ak" (fun ak -> LABEL_TAC "nak" (MATCH_MP RING_NEG ak)) THEN
  USE_THEN "fk" (fun fk -> USE_THEN "ck" (fun ck -> USE_THEN "lpc" (fun lpc ->
   USE_THEN "nak" (fun nak -> USE_THEN "cn" (fun cn -> USE_THEN "lpn"
    (fun lpn -> REWRITE_TAC[MATCH_MP fl2
      (CONJ fk (CONJ ck (CONJ lpc (CONJ (ISPEC `p:num`
        (MATCH_MP RING_POW nak)) (CONJ cn lpn)))))])))))) THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k (ring_neg k (a:A)) p) (ring_pow k lam p) =
    ring_pow k (ring_neg k (ring_div k a lam)) p`
   SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    USE_THEN "lk" (fun lk -> USE_THEN "ak" (fun ak ->
     USE_THEN "nak" (fun nak ->
      let ik = MATCH_MP RING_INV lk in
      REWRITE_TAC[MATCH_MP RING_INV_POW lk;
                  GSYM(MATCH_MP RING_MUL_POW (CONJ nak ik));
                  MATCH_MP RING_MUL_LNEG (CONJ ak ik)])));
    ALL_TAC] THEN
  USE_THEN "ya" (fun ya -> USE_THEN "sneg" (fun sn ->
   USE_THEN "spow" (fun sp ->
    let nv = MATCH_MP sn ya in
    let pw = MP (SPECL [`ring_neg k (ring_div k (a:A) lam)`; `p:num`] sp)
                (CONJUNCT1 nv) in
    REWRITE_TAC[CONJUNCT2 pw; CONJUNCT2 nv]))));;

(* ------------------------------------------------------------------------- *)
(* The level one law when all the residues vanish: coordinates a j, b j with *)
(* abv (a j) < abv lam and abv (b j) < abv lam^p have s (a j / lam) = 0 =    *)
(* s (b j / lam^p), and the functions of the law exist (ef = 0).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_LEVEL_ONE_TRIVIAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam ca cq.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
     (!j. j < t
          ==> ca j IN ring_carrier k /\ cq j IN ring_carrier k /\
              abv (ca j) < abv lam /\ abv (cq j) < abv lam pow p)
     ==> ?hh hh' c0.
            hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                    (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
            hh' IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                     (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
            c0 IN IMAGE s v /\
            (!j. j < t
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (ys j) (ring_mul fb (r1 (ts j)) hh) =
                     s (ring_div k (ca j) lam) /\
                     curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (ys j) (ring_mul fb (r1 (ts j)) hh') =
                     s (ring_div k (cq j) (ring_pow k lam p))) /\
            (!e. e < m
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xs e) hh' =
                     ring_add fb
                      (ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs e) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           (xs e) hh))
                      c0)`,
  let lemma = prove
   (`!(r:C ring) ui w n.
        ui IN ring_carrier r /\ w IN ring_carrier r /\ ~(n = 0)
        ==> ring_0 r =
            ring_add r (ring_0 r)
             (ring_add r
               (ring_mul r (ring_add r (ring_0 r) (ring_0 r)) ui)
               (ring_mul r (ring_pow r (ring_neg r (ring_0 r)) n) w))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_NEG_0; RING_POW_ZERO] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL_LZERO; RING_0]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat pp pp1 lk ln small" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "av",2; "ub",3; "ch1",4; "fk",10; "fj",11] THEN
    LABEL_TAC "xf" (el 15 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS (CONJ c a)))))) THEN
  USE_THEN "ch1" (fun ch -> USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
    let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP ch)) in
    LABEL_TAC "sker" (el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pp -> USE_THEN "pp1" (fun p1 ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS c) in
    LABEL_TAC "kz" (el 1 ths) THEN LABEL_TAC "evp" (el 8 ths) THEN
    LABEL_TAC "chp" (EQ_MP (SYM(MATCH_MP CURVE_COVER_RESIDUE_CHAR
      (CONJ c pp))) p1)))) THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "pn" (MATCH_MP PRIME_IMP_NZ th)) THEN
  SUBGOAL_THEN
   `!x d. x IN ring_carrier k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
          (abv:A->real) x < abv d
          ==> (s:A->C) (ring_div k x d) = ring_0 fb`
   (LABEL_TAC "sdz") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `d:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xk") (CONJUNCTS_THEN2
     (LABEL_TAC "dk") (CONJUNCTS_THEN2 (LABEL_TAC "dn")
       (LABEL_TAC "lt")))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `abv:A->real`; `ring_div k (x:A) d`]
     ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "xk"
       (fun xk -> USE_THEN "dk" (fun dk -> USE_THEN "dn" (fun dn ->
        REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_DIV
          (CONJ fk (CONJ av (CONJ xk dk)));
          MATCH_MP REAL_LT_LDIV_EQ (MATCH_MP ABSOLUTE_VALUE_POS_LT
            (CONJ av (CONJ dk dn))); REAL_MUL_LID]))))) THEN
      USE_THEN "lt" ACCEPT_TAC;
      DISCH_THEN(fun th -> USE_THEN "sker" (fun sk ->
        REWRITE_TAC[MATCH_MP sk (CONJUNCT1 th); CONJUNCT2 th]))];
    ALL_TAC] THEN
  USE_THEN "lk" (fun lk -> USE_THEN "fk" (fun fk -> USE_THEN "ln" (fun ln ->
    LABEL_TAC "lpc" (ISPEC `p:num` (MATCH_MP RING_POW lk)) THEN
    LABEL_TAC "lpn" (REWRITE_RULE[ln]
      (ISPEC `p:num` (MATCH_MP FIELD_POW_EQ_0 (CONJ fk lk))))))) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (s:A->C) (ring_div k (ca j) lam) = ring_0 fb /\
            s (ring_div k (cq j) (ring_pow k lam p)) = ring_0 fb`
   (LABEL_TAC "sz") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "small" (fun sm ->
      let cs = CONJUNCTS(MATCH_MP sm jl) in
      CONJ_TAC THEN USE_THEN "sdz" MATCH_MP_TAC THEN
      REWRITE_TAC[el 0 cs; el 1 cs; el 2 cs])) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "lk" (fun lk ->
      REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_POW
        (CONJ av (CONJ (MATCH_MP FIELD_NONTRIVIAL fk) lk))]))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "small" (fun sm ->
      ACCEPT_TAC(el 3 (CONJUNCTS(MATCH_MP sm jl)))));
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `p:num`; `ring_0 fb:C`; `ring_0 fb:C`;
    `\j:num. (s:A->C) (ring_div k (ca j) lam)`;
    `\j:num. (s:A->C) (ring_div k (cq j) (ring_pow k lam p))`]
   CURVE_COVER_FROBENIUS_POLAR_LAW)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[RING_0; CURVE_ORD_0; INT_LE_REFL] THEN
  USE_THEN "kz" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(fun le -> USE_THEN "xf" (fun xf ->
      USE_THEN "evp" (fun ev -> USE_THEN "kz" (fun kz ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP (el 0 (CONJUNCTS(MATCH_MP ev
          (CONJUNCT1(MATCH_MP xf le))))) kz))))));
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "sz" (fun sz ->
    REWRITE_TAC[MATCH_MP sz jl])) THEN
  USE_THEN "kz" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `ring_0 fb:C` THEN
  USE_THEN "jl" (fun jl -> USE_THEN "fj" (fun fj ->
    let cs = CONJUNCTS(MATCH_MP fj jl) in
    REWRITE_TAC[el 4 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP (el 0 cs)))] THEN
    MATCH_MP_TAC lemma THEN
    USE_THEN "pn" (fun pn -> REWRITE_TAC[pn]) THEN
    REWRITE_TAC[MATCH_MP RING_INV (el 6 cs);
                MATCH_MP RING_POW (MATCH_MP RING_INV (el 6 cs))])));;

(* ------------------------------------------------------------------------- *)
(* The level one law: for x in K0 with rho(x) <= abv lam, all                *)
(* abv (d_j(x^p)) <= abv lam^p, and the residues al j = s (d_j(x) / lam),    *)
(* be j = s (d_j(x^p) / lam^p) are the polar parts of two functions hh, hh'  *)
(* of vsp with hh'(xs e) = hh(xs e)^p - hh(xs e) + c0 at all the nodes.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_LEVEL_ONE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x.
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
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ curve_cover_k0_radius (k,l) h abv
            (dom1,pm1) (t,ys,ts) (x) <= abv lam
     ==> (!j. j < t ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
         (t,ys,ts) (group_pow (curve_pic0 (k,l) h) (x) p) j) <= abv lam pow
         p) /\
         ?hh hh' c0.
            hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
          (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\ hh' IN
              curve_lspace (subfield_generated fb (IMAGE s v),fb) I
          (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\ c0 IN IMAGE s
              v /\
            (!j. j < t
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I (ys
                     (j))
            (ring_mul fb (r1 (ts (j))) (hh)) = s (ring_div k
                (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) (x)
                j) lam) /\
                     curve_eval (subfield_generated fb (IMAGE s v),fb) I (ys
                         (j))
            (ring_mul fb (r1 (ts (j))) (hh')) =
                     s (ring_div k (curve_cover_k0_coordinate (k,l) h
                         (dom1,pm1) (t,ys,ts) (group_pow (curve_pic0 (k,l) h)
                         (x) p) j) (ring_pow k lam p))) /\
            (!e. e < m
                 ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs
                     (e)) (hh') =
                     ring_add fb
                      (ring_sub fb (ring_pow fb (curve_eval
                          (subfield_generated fb (IMAGE s v),fb) I (xs (e))
                          (hh)) p) (curve_eval (subfield_generated fb (IMAGE
                          s v),fb) I (xs (e)) (hh)))
                      c0)`,
  let strict_tac =
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "strict" (fun st ->
        MP_TAC(CONJUNCT2(MATCH_MP st jl)))) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
      `ts:num->B`; `p:num`; `lam:A`;
      `curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
         (t,(ys:num->C->bool),ts) x`;
      `curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
         (t,(ys:num->C->bool),ts) (group_pow (curve_pic0 (k,l) h) x p)`]
     CURVE_COVER_LEVEL_ONE_TRIVIAL) THEN
    ANTS_TAC THENL
     [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "strict" (fun st ->
        USE_THEN "ka" (fun ka -> USE_THEN "kq" (fun kq ->
          REWRITE_TAC[MATCH_MP st jl; MATCH_MP ka jl; MATCH_MP kq jl]))));
      DISCH_THEN ACCEPT_TAC]
  and dist3 = prove
   (`!(r:C ring) n rg sl ui st w.
        n IN ring_carrier r /\ rg IN ring_carrier r /\
        sl IN ring_carrier r /\ ui IN ring_carrier r /\
        st IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_mul r n
              (ring_add r rg
                (ring_add r (ring_mul r sl ui) (ring_mul r st w))) =
            ring_add r (ring_mul r n rg)
              (ring_add r (ring_mul r (ring_mul r n sl) ui)
                          (ring_mul r (ring_mul r n st) w))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base xk rle" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["fe",0; "vs",1; "av",2; "ub",3; "ch1",4; "ffb",7; "fk",10; "fj",11] THEN
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)) THEN
    (let rs = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
     LABEL_TAC "yf" (el 11 rs) THEN LABEL_TAC "xf" (el 15 rs)))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "vk" (el 13 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h v ((fb:C ring),s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt))`
   (LABEL_TAC "mk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    USE_THEN "xk" (fun xk -> USE_THEN "mk" (fun mk ->
      let fx = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp xk))
      and fm = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp mk)) in
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["na",el 0 fx; "ka",el 1 fx; "ra0",el 2 fx; "ra1",el 3 fx;
        "rab",el 4 fx; "kq",el 1 fm; "rqb",el 4 fm]))))) THEN
  USE_THEN "av" (fun av -> USE_THEN "lamk" (fun lk ->
    LABEL_TAC "al0" (MATCH_MP ABSOLUTE_VALUE_POS (CONJ av lk)))) THEN
  SUBGOAL_THEN `&0 < (abv:A->real) lam /\ abv lam < &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "alp") (LABEL_TAC "al1")) THENL
   [MP_TAC(SPECL [`(abv:A->real) lam`; `p - 1`] REAL_POW_EQ_0) THEN
    MP_TAC(SPECL [`p - 1`; `(abv:A->real) lam`] REAL_POW_LE_1) THEN
    USE_THEN "lamp" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(p - 1 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "p2" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "pp0" MP_TAC THEN USE_THEN "pp1" MP_TAC THEN
    USE_THEN "al0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(lam:A = ring_0 k)` (LABEL_TAC "ln") THENL
   [DISCH_THEN(fun th -> USE_THEN "alp" MP_TAC THEN REWRITE_TAC[th]) THEN
    USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av;
                                          REAL_LT_REFL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) lam pow p = abv (ring_of_num k p) * abv lam`
   (LABEL_TAC "alpp") THENL
   [USE_THEN "lamp" (SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `x = group_id (curve_pic0 (k,l) (h:A->B))` THENL
   [POP_ASSUM(LABEL_TAC "xid") THEN
    SUBGOAL_THEN
     `!j. j < t
          ==> (abv:A->real)
                (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                   (t,(ys:num->C->bool),ts) x j) < abv lam /\
              abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     (group_pow (curve_pic0 (k,l) h) x p) j) <
              abv lam pow p`
     (LABEL_TAC "strict") THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
      USE_THEN "xid" (fun th -> REWRITE_TAC[th; GROUP_POW_ID]) THEN
      USE_THEN "jl" (fun jl -> USE_THEN "cid" (fun ci ->
        REWRITE_TAC[MATCH_MP ci jl])) THEN
      USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
      USE_THEN "alp" (fun th -> REWRITE_TAC[th; MATCH_MP REAL_POW_LT th]);
      strict_tac];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "xn") THEN
  ASM_CASES_TAC
   `curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
      (t,(ys:num->C->bool),ts) x < abv lam` THENL
   [POP_ASSUM(LABEL_TAC "rlt") THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
      (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
       USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs -> USE_THEN "xk"
        (fun xk -> USE_THEN "xn" (fun xn -> USE_THEN "rlt" (fun lt ->
         LABEL_TAC "rq" (CONJUNCT1(MATCH_MP CURVE_COVER_K0_LEVEL_SMALL
          (CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1
            (CONJ lk (CONJ lp (CONJ bs (CONJ xk (CONJ xn
              lt))))))))))))))))))))))))))) THEN
    SUBGOAL_THEN
     `!j. j < t
          ==> (abv:A->real)
                (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                   (t,(ys:num->C->bool),ts) x j) < abv lam /\
              abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     (group_pow (curve_pic0 (k,l) h) x p) j) <
              abv lam pow p`
     (LABEL_TAC "strict") THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
      USE_THEN "jl" (fun jl -> USE_THEN "rab" (fun rab -> USE_THEN "rqb"
       (fun rqb -> MP_TAC(MATCH_MP rab jl) THEN MP_TAC(MATCH_MP rqb jl)))) THEN
      USE_THEN "rq" SUBST1_TAC THEN USE_THEN "alpp" SUBST1_TAC THEN
      USE_THEN "pp0" (fun p0 -> USE_THEN "rlt" (fun lt ->
        MP_TAC(MATCH_MP REAL_LT_LMUL (CONJ p0 lt)))) THEN
      USE_THEN "rlt" MP_TAC THEN REAL_ARITH_TAC;
      strict_tac];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "nlt") THEN
  SUBGOAL_THEN
   `curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
      (t,(ys:num->C->bool),ts) x = abv lam`
   (LABEL_TAC "req") THENL
   [USE_THEN "rle" MP_TAC THEN USE_THEN "nlt" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "pp" (fun pp -> USE_THEN "xn" (fun xn ->
    let hyp z = CONJ c (CONJ g (CONJ a z)) in
    LABEL_TAC "nz" (CONJUNCT1(MATCH_MP CURVE_COVER_K0_NONTRIVIAL
      (hyp (CONJ xk xn)))) THEN
    MP_TAC(MATCH_MP CURVE_COVER_K0_POW_COORDINATES
      (hyp (CONJ xk pp))))))))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "zero") MP_TAC) THENL
   [USE_THEN "nz" (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
     MP_TAC)) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "zero" (fun z ->
      REWRITE_TAC[MATCH_MP z jl]));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `e1:C` (X_CHOOSE_THEN `c2:C`
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
    (CONJUNCTS_THEN2 (LABEL_TAC "e1c") (CONJUNCTS_THEN2 (LABEL_TAC "ereg")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2k") (CONJUNCTS_THEN2 (LABEL_TAC "c2e")
      (CONJUNCTS_THEN2 (LABEL_TAC "pole") (LABEL_TAC "fib"))))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "pp" (fun pp -> USE_THEN "cv" (fun cv ->
    USE_THEN "cn" (fun cn -> USE_THEN "pole" (fun po -> USE_THEN "fib"
     (fun fib ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_POW_LEVEL_BOUNDS
       (CONJ c (CONJ g (CONJ a (CONJ xk (CONJ pp (CONJ cv (CONJ cn
          (CONJ po fib))))))))) in
      LABEL_TAC "b1" (el 0 ths) THEN LABEL_TAC "b2" (el 1 ths) THEN
      LABEL_TAC "b3" (el 2 ths)))))))))) THEN
  USE_THEN "req" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk cv))) THEN
  LABEL_TAC "pk" (ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  MAP_EVERY (fun (nm,tm) -> ABBREV_TAC (mk_eq(mk_var(nm,type_of tm),tm)) THEN
                           POP_ASSUM(K ALL_TAC))
   ["ca",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts) x`;
    "cq",`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
            (t,(ys:num->C->bool),ts)
            (group_pow (curve_pic0 (k,l) h) x p)`] THEN
  SUBGOAL_THEN `(abv:A->real) c = abv lam pow p` (LABEL_TAC "ceq") THENL
   [SUBGOAL_THEN
     `(abv:A->real) (ring_of_num k p) * abv lam pow 2 <= abv lam pow p`
     MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
      USE_THEN "alpp" (fun th -> REWRITE_TAC[GSYM th]) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN USE_THEN "al0" ACCEPT_TAC;
        USE_THEN "al1" MP_TAC THEN REAL_ARITH_TAC];
      USE_THEN "b1" MP_TAC THEN USE_THEN "b2" MP_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t ==> (abv:A->real) (cq j) <= abv lam pow p`
   (LABEL_TAC "abd") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "kq" (fun kq ->
     USE_THEN "pk" (fun pk -> USE_THEN "av" (fun av -> USE_THEN "na" (fun na ->
      USE_THEN "rab" (fun rab -> USE_THEN "b3" (fun b3 ->
       let ak = MATCH_MP ka jl and qk = MATCH_MP kq jl in
       let pak = MATCH_MP RING_MUL (CONJ pk ak) in
       let dk = MATCH_MP RING_SUB (CONJ qk pak) in
       GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(MATCH_MP
         (RING_RULE `!r x y:A. ring_add r y (ring_sub r x y) = x`)
         (CONJ qk pak))] THEN
       MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
         (CONJ na (CONJ pak dk))) THEN
       REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av (CONJ pk ak))] THEN
       MP_TAC(MATCH_MP b3 jl) THEN
       MP_TAC(MATCH_MP REAL_LE_LMUL
         (CONJ (MATCH_MP ABSOLUTE_VALUE_POS (CONJ av pk))
               (MATCH_MP rab jl))))))))))) THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "alpp" (fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "abd" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!x d. x IN ring_carrier k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
          (abv:A->real) x <= abv d
          ==> ring_div k x d IN v`
   (LABEL_TAC "qv") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `d:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xk'") (CONJUNCTS_THEN2
     (LABEL_TAC "dk") (CONJUNCTS_THEN2 (LABEL_TAC "dn")
      (LABEL_TAC "le")))) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "ub" (fun ub ->
     USE_THEN "xk'" (fun xk -> USE_THEN "dk" (fun dk ->
      MP_TAC(MATCH_MP ABSOLUTE_VALUE_LE_UNIT_BALL
        (CONJ fk (CONJ av (CONJ ub (CONJ xk dk))))))))))  THEN
    USE_THEN "dn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "le" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "lamk" (fun lk -> USE_THEN "fk" (fun fk -> USE_THEN "ln" (fun ln ->
   USE_THEN "av" (fun av ->
    let pw n = ISPEC n (MATCH_MP RING_POW lk)
    and nz n = REWRITE_RULE[ln] (ISPEC n
                 (MATCH_MP FIELD_POW_EQ_0 (CONJ fk lk)))
    and ab n = ISPEC n (MATCH_MP ABSOLUTE_VALUE_POW
                 (CONJ av (CONJ (MATCH_MP FIELD_NONTRIVIAL fk) lk))) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     ["lpc",pw `p:num`; "lpn",nz `p:num`; "lpa",ab `p:num`;
      "lqc",pw `p - 1`; "lqn",nz `p - 1`; "lqa",ab `p - 1`])))) THEN
  SUBGOAL_THEN
   `ring_div k (ring_of_num k p) (ring_pow k (lam:A) (p - 1)) IN v /\
    ring_div k (c:A) (ring_pow k lam p) IN v`
   (CONJUNCTS_THEN2 (LABEL_TAC "ypv") (LABEL_TAC "ycv")) THENL
   [CONJ_TAC THEN USE_THEN "qv" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "lqa" SUBST1_TAC THEN USE_THEN "lamp" SUBST1_TAC THEN
      REWRITE_TAC[REAL_LE_REFL];
      USE_THEN "lpa" SUBST1_TAC THEN USE_THEN "ceq" SUBST1_TAC THEN
      REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ring_div k ((ca:num->A) j) lam IN v /\
            ring_div k ((cq:num->A) j) (ring_pow k lam p) IN v /\
            (?rg. rg IN (ys:num->C->bool) j /\
                  (e1:C) =
                  ring_add fb rg
                   (ring_add fb
                     (ring_mul fb
                       (s (ring_div k
                            (ring_sub k (cq j)
                              (ring_mul k (ring_of_num k p) (ca j)))
                            (c:A)))
                       (ring_inv fb ((r1:B->C) (ts j))))
                     (ring_mul fb
                       (s (ring_div k (ring_pow k (ring_neg k (ca j)) p) c))
                       (ring_pow fb (ring_inv fb (r1 (ts j))) p)))) /\
            ring_mul fb (s (ring_div k c (ring_pow k lam p)))
              (s (ring_div k
                   (ring_sub k (cq j) (ring_mul k (ring_of_num k p) (ca j)))
                   c)) =
            ring_add fb (s (ring_div k (ca j) lam))
                        (s (ring_div k (cq j) (ring_pow k lam p))) /\
            ring_mul fb (s (ring_div k c (ring_pow k lam p)))
              (s (ring_div k (ring_pow k (ring_neg k (ca j)) p) c)) =
            ring_pow fb (ring_neg fb (s (ring_div k (ca j) lam))) p`
   (LABEL_TAC "perj") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    SUBGOAL_THEN
     `(abv:A->real) (ring_of_num k p) * abv ((ca:num->A) j) pow 2 <
      abv (c:A)`
     (LABEL_TAC "st") THENL
     [USE_THEN "ceq" SUBST1_TAC THEN USE_THEN "alpp" SUBST1_TAC THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN
      USE_THEN "pp0" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `(abv:A->real) lam pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN
        USE_THEN "jl" (fun jl -> USE_THEN "rab" (fun rab ->
         USE_THEN "ka" (fun ka -> USE_THEN "av" (fun av ->
          REWRITE_TAC[MATCH_MP rab jl;
            MATCH_MP ABSOLUTE_VALUE_POS (CONJ av (MATCH_MP ka jl))]))));
        REWRITE_TAC[REAL_POW_2] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN
        USE_THEN "alp" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "al1" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ka" (fun ka -> USE_THEN "kq" (fun kq ->
     USE_THEN "qv" (fun qv -> USE_THEN "lamk" (fun lk ->
      USE_THEN "ln" (fun ln -> USE_THEN "rab" (fun rab ->
       USE_THEN "abd" (fun abd -> USE_THEN "lpc" (fun lpc ->
        USE_THEN "lpn" (fun lpn -> USE_THEN "lpa" (fun lpa ->
         let ak = MATCH_MP ka jl and qk = MATCH_MP kq jl in
         LABEL_TAC "ak" ak THEN LABEL_TAC "qk" qk THEN
         LABEL_TAC "yav" (MATCH_MP qv
           (CONJ ak (CONJ lk (CONJ ln (MATCH_MP rab jl))))) THEN
         LABEL_TAC "ybv" (MATCH_MP qv
           (CONJ qk (CONJ lpc (CONJ lpn
             (SUBS[SYM lpa] (MATCH_MP abd jl))))))))))))))))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "fib" (fun fib ->
     USE_THEN "st" (fun st ->
      let th = MATCH_MP fib jl in
      LABEL_TAC "linv" (CONJUNCT1 th) THEN
      LABEL_TAC "topv" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "rgx" (MATCH_MP (CONJUNCT2(CONJUNCT2 th)) st)))) THEN
    USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
     USE_THEN "ch1" (fun ch -> USE_THEN "p2" (fun p2 ->
      USE_THEN "lamk" (fun lk -> USE_THEN "ln" (fun ln ->
       USE_THEN "pk" (fun pk -> USE_THEN "ck" (fun ck ->
        USE_THEN "cn" (fun cn -> USE_THEN "ak" (fun ak ->
         USE_THEN "qk" (fun qk -> USE_THEN "yav" (fun yav ->
          USE_THEN "ybv" (fun ybv -> USE_THEN "ypv" (fun ypv ->
           USE_THEN "ycv" (fun ycv -> USE_THEN "linv" (fun linv ->
            USE_THEN "topv" (fun topv -> USE_THEN "base" (fun base ->
             let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP ch)) in
             let p1 = MATCH_MP (ARITH_RULE `2 <= p ==> 1 <= p`) p2 in
             LABEL_TAC "res"
              (MATCH_MP REGULAR_PROLONGATION_RESIDUE_LEVEL_ONE
               (CONJ fe (CONJ vs (CONJ rp (CONJ p1 (CONJ lk (CONJ ln
                (CONJ pk (CONJ ck (CONJ cn (CONJ ak (CONJ qk (CONJ yav
                 (CONJ ybv (CONJ ypv (CONJ ycv (CONJ linv (CONJ topv
                  base)))))))))))))))))))))))))))))))))))) THEN
    USE_THEN "yav" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ybv" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "res" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rgx" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "pp" (fun pp ->
   USE_THEN "pp1" (fun pp1 ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS cov) in
    LABEL_TAC "isub" (REWRITE_RULE[SUBSET] (el 0 ths)) THEN
    LABEL_TAC "imul" (el 3 ths) THEN LABEL_TAC "iev" (el 8 ths) THEN
    LABEL_TAC "chp" (EQ_MP (SYM(MATCH_MP CURVE_COVER_RESIDUE_CHAR
      (CONJ cov pp))) pp1)))) THEN
  USE_THEN "ycv" (fun th ->
    LABEL_TAC "nui" (MATCH_MP
      (ISPECL [`s:A->C`; `v:A->bool`] FUN_IN_IMAGE) th)) THEN
  ABBREV_TAC `nu:C = s (ring_div k (c:A) (ring_pow k lam p))` THEN
  USE_THEN "nui" (fun th -> USE_THEN "isub" (fun sb ->
    LABEL_TAC "nuc" (MATCH_MP sb th))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `p:num`; `ring_mul fb nu (e1:C)`; `ring_mul fb nu (c2:C)`;
    `\j:num. (s:A->C) (ring_div k ((ca:num->A) j) lam)`;
    `\j:num. (s:A->C) (ring_div k ((cq:num->A) j) (ring_pow k lam p))`]
   CURVE_COVER_FROBENIUS_POLAR_LAW)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (LABEL_TAC "ny")) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_mul fb nu (e1:C)`] CURVE_PLACE_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    USE_THEN "py" (fun th -> REWRITE_TAC
      [el 2 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))]) THEN
    CONJ_TAC THENL
     [USE_THEN "py" (fun py -> USE_THEN "iev" (fun iev ->
       USE_THEN "nui" (fun nui -> ACCEPT_TAC(CONJUNCT1
        (MATCH_MP (CONJUNCT1(MATCH_MP iev py)) nui)))));
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `e1:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "e1c" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ereg" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "imul" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "xf" (fun xf ->
     USE_THEN "iev" (fun iev ->
     USE_THEN "nui" (fun nui -> USE_THEN "c2e" (fun c2e ->
      let pl = CONJUNCT1(MATCH_MP xf le) in
      let ths = CONJUNCTS(MATCH_MP iev pl) in
      LABEL_TAC "pe" pl THEN LABEL_TAC "xnd" (CONJUNCT2(MATCH_MP xf le)) THEN
      LABEL_TAC "nue" (MATCH_MP (el 0 ths) nui) THEN
      LABEL_TAC "mule" (el 2 ths) THEN
      LABEL_TAC "c2ee" (MATCH_MP c2e le)))))) THEN
    SUBGOAL_THEN `(e1:C) IN (xs:num->C->bool) e` (LABEL_TAC "e1e") THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(xs:num->C->bool) e`; `e1:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "pe" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "e1c" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ereg" MATCH_MP_TAC THEN
      USE_THEN "pe" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "eq")
       (LABEL_TAC "jl"))) THEN
      USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
        MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP yf jl))))) THEN
      USE_THEN "eq" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "xnd" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "mule" (fun mule -> USE_THEN "nue" (fun nue ->
     USE_THEN "e1e" (fun e1e ->
      REWRITE_TAC[MATCH_MP mule (CONJ (CONJUNCT1 nue) e1e)]))) THEN
    USE_THEN "nue" (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    USE_THEN "c2ee" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "perj" (fun perj ->
   USE_THEN "fj" (fun fj ->
   USE_THEN "fib" (fun fib -> USE_THEN "isub" (fun isub ->
    USE_THEN "iev" (fun iev -> USE_THEN "nui" (fun nui ->
     let ths = CONJUNCTS(MATCH_MP perj jl) in
     let fs = CONJUNCTS(MATCH_MP fj jl) in
     let th = MATCH_MP fib jl in
     let cr z = MATCH_MP isub (MATCH_MP
       (ISPECL [`s:A->C`; `v:A->bool`] FUN_IN_IMAGE) z) in
     LABEL_TAC "yav" (el 0 ths) THEN LABEL_TAC "ybv" (el 1 ths) THEN
     LABEL_TAC "rgx" (el 2 ths) THEN LABEL_TAC "id1" (el 3 ths) THEN
     LABEL_TAC "id2" (el 4 ths) THEN LABEL_TAC "pj" (el 0 fs) THEN
     LABEL_TAC "ysub" (el 5 fs) THEN LABEL_TAC "uc" (el 6 fs) THEN
     LABEL_TAC "slc" (cr (CONJUNCT1 th)) THEN
     LABEL_TAC "stc" (cr (CONJUNCT1(CONJUNCT2 th))) THEN
     LABEL_TAC "nuy" (CONJUNCT1
       (MATCH_MP (CONJUNCT1(MATCH_MP iev (el 0 fs))) nui))))))))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "yav" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "ybv" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rgx" (X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
   (LABEL_TAC "e1eq"))) THEN
  USE_THEN "pj" (fun pj -> USE_THEN "rgy" (fun rgy ->
    LABEL_TAC "rgc" (MATCH_MP (REWRITE_RULE[SUBSET]
      (el 3 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP pj)))) rgy))) THEN
  EXISTS_TAC `ring_mul fb nu (rg:C)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "id1" (SUBST1_TAC o SYM) THEN
  USE_THEN "id2" (SUBST1_TAC o SYM) THEN
  USE_THEN "e1eq" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MATCH_MP_TAC dist3 THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC RING_INV THEN USE_THEN "uc" ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_INV THEN
    USE_THEN "uc" ACCEPT_TAC]);;

(* ========================================================================= *)
(* 5. THE p-TORSION OF K0.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of order p of K0 has the radius abv lam.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_RADIUS = prove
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
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h) /\ ~(u = group_id (curve_pic0
            (k,l) h))
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (u) = abv lam`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up un" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))) THEN
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "uk" (fun uk -> USE_THEN "un" (fun un ->
    LABEL_TAC "rpos" (CONJUNCT2(MATCH_MP CURVE_COVER_K0_NONTRIVIAL
      (CONJ c (CONJ g (CONJ a (CONJ uk un))))))))))) THEN
  SUBGOAL_THEN
   `curve_cover_k0_radius (k,l) (h:A->B) abv (dom1,pm1)
      (t,(ys:num->C->bool),ts) (group_id (curve_pic0 (k,l) h)) <= &0`
   (LABEL_TAC "rid") THENL
   [REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE; REAL_LE_REFL] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "cid" (fun ci ->
      REWRITE_TAC[MATCH_MP ci jl])) THEN
    USE_THEN "av" (fun av ->
      REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av; REAL_LE_REFL]);
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(x < y) /\ ~(y < x) ==> (x:real) = y`) THEN
  CONJ_TAC THEN DISCH_THEN(LABEL_TAC "lt") THENL
   [USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
      (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
       USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs -> USE_THEN "uk"
        (fun uk -> USE_THEN "un" (fun un -> USE_THEN "lt" (fun lt ->
         MP_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_K0_LEVEL_SMALL
          (CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1
            (CONJ lk (CONJ lp (CONJ bs (CONJ uk (CONJ un
              lt))))))))))))))))))))))))))) THEN
    USE_THEN "up" SUBST1_TAC THEN USE_THEN "rid" MP_TAC THEN
    USE_THEN "pp0" (fun p0 -> USE_THEN "rpos" (fun rp ->
      MP_TAC(MATCH_MP REAL_LT_MUL (CONJ p0 rp)))) THEN
    REAL_ARITH_TAC;
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
      (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
       USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs -> USE_THEN "uk"
        (fun uk -> USE_THEN "lt" (fun lt ->
         MP_TAC(MATCH_MP CURVE_COVER_K0_LEVEL_LARGE
          (CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1
            (CONJ lk (CONJ lp (CONJ bs (CONJ uk
              lt)))))))))))))))))))))))) THEN
    USE_THEN "up" SUBST1_TAC THEN USE_THEN "rid" MP_TAC THEN
    USE_THEN "rpos" (fun rp ->
      MP_TAC(SPEC `p:num` (MATCH_MP REAL_POW_LT rp))) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of a quotient: for x, x' in K0 of radius at most a,       *)
(* d_j(x / x') = d_j(x) - d_j(x') up to a term of absolute value at most     *)
(* a^2.                                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_DIV_COORDINATES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x x' (a:real).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     x' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x <= a /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x' <= a
     ==> !j. j < t
             ==> abv (ring_sub k
                       (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                          (group_div (curve_pic0 (k,l) h) x x') j)
                       (ring_sub k
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x j)
                         (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) x' j))) <= a * a`,
  let lemma = prove
   (`!(r:A ring) m x y i.
        m IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ i IN ring_carrier r
        ==> ring_sub r m (ring_sub r x y) =
            ring_sub r (ring_sub r m (ring_add r x i))
                       (ring_sub r (ring_0 r) (ring_add r y i))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk yk xa ya" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "sg" (fun sg -> USE_THEN "yk" (fun yk -> USE_THEN "xk" (fun xk ->
    let ik = MATCH_MP IN_SUBGROUP_INV (CONJ sg yk) in
    LABEL_TAC "ik" ik THEN
    LABEL_TAC "mk" (MATCH_MP IN_SUBGROUP_MUL (CONJ sg (CONJ xk ik))) THEN
    LABEL_TAC "yc" (MATCH_MP (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBGROUP_OF_IMP_SUBSET sg)) yk)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "xk" (fun xk -> USE_THEN "yk" (fun yk -> USE_THEN "ik" (fun ik ->
    USE_THEN "mk" (fun mk ->
     let hyp z = CONJ c (CONJ g (CONJ a z)) in
     let fc z = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp z)) in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      ["na",el 0 (fc xk); "kx",el 1 (fc xk); "rx0",el 2 (fc xk);
       "ky",el 1 (fc yk); "ry0",el 2 (fc yk); "ki",el 1 (fc ik);
       "km",el 1 (fc mk);
       "ri",CONJUNCT2(MATCH_MP CURVE_COVER_K0_RADIUS_MUL
              (hyp (CONJ yk yk)));
       "ad1",MATCH_MP CURVE_COVER_K0_COORDINATE_ADD (hyp (CONJ xk ik));
       "ad2",MATCH_MP CURVE_COVER_K0_COORDINATE_ADD
               (hyp (CONJ yk ik))]))))))) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  REWRITE_TAC[group_div] THEN
  USE_THEN "jl" (fun jl -> USE_THEN "kx" (fun kx -> USE_THEN "ky" (fun ky ->
   USE_THEN "ki" (fun ki -> USE_THEN "km" (fun km -> USE_THEN "ad1" (fun ad1 ->
    USE_THEN "ad2" (fun ad2 -> USE_THEN "cid" (fun cid ->
     USE_THEN "yc" (fun yc -> USE_THEN "ri" (fun ri ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       ["dx",MATCH_MP kx jl; "dy",MATCH_MP ky jl; "di",MATCH_MP ki jl;
        "dm",MATCH_MP km jl;
        "b1",REWRITE_RULE[ri] (MATCH_MP ad1 jl);
        "b2",REWRITE_RULE[ri; MATCH_MP GROUP_MUL_RINV yc; MATCH_MP cid jl]
               (MATCH_MP ad2 jl)])))))))))) THEN
  USE_THEN "dm" (fun dm -> USE_THEN "dx" (fun dx -> USE_THEN "dy" (fun dy ->
   USE_THEN "di" (fun di -> USE_THEN "na" (fun na ->
    let a1k = MATCH_MP RING_SUB (CONJ dm (MATCH_MP RING_ADD (CONJ dx di)))
    and a2k = MATCH_MP RING_SUB (CONJ (ISPEC `k:A ring` RING_0)
                (MATCH_MP RING_ADD (CONJ dy di))) in
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [MATCH_MP lemma (CONJ dm (CONJ dx (CONJ dy di)))] THEN
    MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE
     (CONJ na (CONJ a1k a2k)))))))) THEN
  USE_THEN "b1" MP_TAC THEN USE_THEN "b2" MP_TAC THEN
  USE_THEN "rx0" (fun rx0 -> USE_THEN "ry0" (fun ry0 ->
   USE_THEN "xa" (fun xa ->
   USE_THEN "ya" (fun ya ->
    MP_TAC(MATCH_MP REAL_LE_MUL2 (CONJ rx0 (CONJ xa (CONJ ry0 ya)))) THEN
    MP_TAC(MATCH_MP REAL_LE_MUL2 (CONJ ry0 (CONJ ya (CONJ ry0 ya)))))))) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element lam with abv lam^(p-1) = abv p, where 0 < abv p < 1, has       *)
(* 0 < abv lam < 1 and is not 0.                                             *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS = prove
 (`!(k:A ring) abv p lam.
        absolute_value k abv /\ prime p /\
        &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
        lam IN ring_carrier k /\
        abv lam pow (p - 1) = abv (ring_of_num k p)
        ==> &0 < abv lam /\ abv lam < &1 /\ ~(lam = ring_0 k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "av pp pp0 pp1 lamk lamp" THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  USE_THEN "av" (fun av -> USE_THEN "lamk" (fun lk ->
    LABEL_TAC "al0" (MATCH_MP ABSOLUTE_VALUE_POS (CONJ av lk)))) THEN
  SUBGOAL_THEN `&0 < (abv:A->real) lam /\ abv lam < &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "alp") (LABEL_TAC "al1")) THENL
   [MP_TAC(SPECL [`(abv:A->real) lam`; `p - 1`] REAL_POW_EQ_0) THEN
    MP_TAC(SPECL [`p - 1`; `(abv:A->real) lam`] REAL_POW_LE_1) THEN
    USE_THEN "lamp" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(p - 1 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "p2" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "pp0" MP_TAC THEN USE_THEN "pp1" MP_TAC THEN
    USE_THEN "al0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "alp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "al1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> USE_THEN "alp" MP_TAC THEN REWRITE_TAC[th]) THEN
  USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av;
                                        REAL_LT_REFL]));;

(* ------------------------------------------------------------------------- *)
(* An element of K0 with p-th power 1 has radius at most abv lam.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_RADIUS_LE = prove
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
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) u <= abv lam`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "av" (el 2 (CONJUNCTS
      (MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)))) THEN
    LABEL_TAC "cid" (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  USE_THEN "av" (fun av -> USE_THEN "lamk" (fun lk ->
    LABEL_TAC "al0" (MATCH_MP ABSOLUTE_VALUE_POS (CONJ av lk)))) THEN
  ASM_CASES_TAC
   `(u:(B->bool)frag->bool) = group_id (curve_pic0 (k,l) (h:A->B))` THENL
   [POP_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE] THEN
    USE_THEN "al0" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "cid" (fun ci ->
      REWRITE_TAC[MATCH_MP ci jl])) THEN
    USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
    USE_THEN "al0" ACCEPT_TAC;
    POP_ASSUM(LABEL_TAC "un") THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
     USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
      (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
       USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs -> USE_THEN "uk"
        (fun uk -> USE_THEN "up" (fun up -> USE_THEN "un" (fun un ->
         REWRITE_TAC[MATCH_MP CURVE_COVER_K0_TORSION_RADIUS
          (CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1
            (CONJ lk (CONJ lp (CONJ bs (CONJ uk (CONJ up
              un)))))))))))); REAL_LE_REFL])))))))))))))]);;

(* ------------------------------------------------------------------------- *)
(* Two elements of K0 with p-th power 1 whose coordinates differ by less     *)
(* than abv lam are equal: their quotient has p-th power 1 and a radius      *)
(* less than abv lam.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_SEPARATED = prove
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
     group_pow (curve_pic0 (k,l) h) u' p = group_id (curve_pic0 (k,l) h) /\
     (!j. j < t
          ==> abv (ring_sub k
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                       u j)
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                       u' j)) < abv lam)
     ==> u = u'`,
  let lemma = prove
   (`!(r:A ring) m d.
        m IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r (ring_sub r m d) d = m`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up vk vp close" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    LABEL_TAC "av" (el 2 ths) THEN
    LABEL_TAC "ab" (MATCH_MP
      (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ABELIAN_CURVE_PIC0)
      (CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension]
        (el 0 ths))))))) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "sg" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "sg" (fun sg -> USE_THEN "uk" (fun uk -> USE_THEN "vk" (fun vk ->
    let sub = REWRITE_RULE[SUBSET] (MATCH_MP SUBGROUP_OF_IMP_SUBSET sg) in
    LABEL_TAC "uc" (MATCH_MP sub uk) THEN LABEL_TAC "vc" (MATCH_MP sub vk) THEN
    LABEL_TAC "wk" (MATCH_MP IN_SUBGROUP_DIV (CONJ sg (CONJ uk vk)))))) THEN
  USE_THEN "av" (fun av -> USE_THEN "pp" (fun pp -> USE_THEN "pp0" (fun p0 ->
   USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
    USE_THEN "lamp" (fun lp ->
     let ths = CONJUNCTS(MATCH_MP ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS
       (CONJ av (CONJ pp (CONJ p0 (CONJ p1 (CONJ lk lp)))))) in
     LABEL_TAC "alp" (el 0 ths) THEN LABEL_TAC "al1" (el 1 ths))))))) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B))
      (group_div (curve_pic0 (k,l) h) u u') p =
    group_id (curve_pic0 (k,l) h)`
   (LABEL_TAC "wp") THENL
   [USE_THEN "ab" (fun ab -> USE_THEN "uc" (fun uc -> USE_THEN "vc" (fun vc ->
     USE_THEN "up" (fun up -> USE_THEN "vp" (fun vp ->
      let ic = MATCH_MP GROUP_INV vc in
      REWRITE_TAC[group_div;
        MATCH_MP ABELIAN_GROUP_MUL_POW (CONJ ab (CONJ uc ic));
        GSYM(MATCH_MP GROUP_INV_POW vc); up; vp; GROUP_INV_ID] THEN
      MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_ID])))));
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      USE_THEN "uk" (fun uk -> USE_THEN "up" (fun up ->
       USE_THEN "vk" (fun vk -> USE_THEN "vp" (fun vp ->
        USE_THEN "wk" (fun wk -> USE_THEN "wp" (fun wp ->
         let hyp z = CONJ c (CONJ g (CONJ a z)) in
         let lev z = hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk
                       (CONJ lp (CONJ bs z))))))) in
         let ru = MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE
                    (lev (CONJ uk up))
         and rv = MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE
                    (lev (CONJ vk vp)) in
         let fc z = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS
                      (hyp z)) in
         MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
          ["na",el 0 (fc uk); "ku",el 1 (fc uk); "kv",el 1 (fc vk);
           "kw",el 1 (fc wk);
           "dv",MATCH_MP CURVE_COVER_K0_DIV_COORDINATES
                  (hyp (CONJ uk (CONJ vk (CONJ ru rv))));
           "tor",DISCH `~(group_div (curve_pic0 (k,l) (h:A->B)) u u' =
                         group_id (curve_pic0 (k,l) h))`
                  (MATCH_MP CURVE_COVER_K0_TORSION_RADIUS
                    (lev (CONJ wk (CONJ wp (ASSUME
                      `~(group_div (curve_pic0 (k,l) (h:A->B)) u u' =
                         group_id (curve_pic0 (k,l) h))`)))))]
        )))))))))))))))) THEN
  USE_THEN "uc" (fun uc -> USE_THEN "vc" (fun vc ->
    SUBST1_TAC(SYM(MATCH_MP GROUP_DIV_EQ_ID (CONJ uc vc))))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(fun wn -> USE_THEN "tor" (fun tor ->
    MP_TAC(MATCH_MP tor wn))) THEN
  MATCH_MP_TAC(REAL_ARITH `x < y ==> (x:real) = y ==> F`) THEN
  REWRITE_TAC[CURVE_COVER_K0_RADIUS_LT] THEN
  USE_THEN "alp" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "ku" (fun ku -> USE_THEN "kv" (fun kv ->
   USE_THEN "kw" (fun kw -> USE_THEN "na" (fun na -> USE_THEN "dv" (fun dv ->
    USE_THEN "close" (fun cl ->
     let dk = MATCH_MP RING_SUB (CONJ (MATCH_MP ku jl) (MATCH_MP kv jl))
     and wj = MATCH_MP kw jl in
     GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(MATCH_MP lemma (CONJ wj dk))] THEN
     MP_TAC(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE
      (CONJ na (CONJ (MATCH_MP RING_SUB (CONJ wj dk)) dk))) THEN
     MP_TAC(MATCH_MP dv jl) THEN MP_TAC(MATCH_MP cl jl)))))))) THEN
  USE_THEN "alp" (fun alp -> USE_THEN "al1" (fun al1 ->
    MP_TAC(MATCH_MP REAL_LT_LMUL (CONJ alp al1)))) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Equal residues: for a / lam and b / lam in v with the same residue,       *)
(* abv (a - b) < abv lam.                                                    *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_EQ_SMALL = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r lam a b.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_div k a lam IN v /\ ring_div k b lam IN v /\
        s (ring_div k a lam) = s (ring_div k b lam)
        ==> abv (ring_sub k a b) < abv lam`,
  let lemma = prove
   (`!(r:A ring) a b i.
        a IN ring_carrier r /\ b IN ring_carrier r /\ i IN ring_carrier r
        ==> ring_sub r (ring_mul r a i) (ring_mul r b i) =
            ring_mul r (ring_sub r a b) i`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs av ub rp lk ln ak bk ya yb seq" THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "fk"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th)))) THEN
  USE_THEN "vs" (fun th -> LABEL_TAC "vsub"
    (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th)))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "sc" (el 0 ths) THEN LABEL_TAC "sops" (el 2 ths) THEN
    LABEL_TAC "sz" (el 3 ths)))) THEN
  USE_THEN "ak" (fun ak -> USE_THEN "bk" (fun bk -> USE_THEN "lk" (fun lk ->
    LABEL_TAC "dk" (MATCH_MP RING_SUB (CONJ ak bk)) THEN
    LABEL_TAC "yeq" (REWRITE_RULE[GSYM ring_div] (MATCH_MP lemma
      (CONJ ak (CONJ bk (MATCH_MP RING_INV lk)))))))) THEN
  USE_THEN "vsub" (fun vb -> USE_THEN "ya" (fun ya -> USE_THEN "yb" (fun yb ->
   USE_THEN "yeq" (fun yeq ->
    LABEL_TAC "yv" (SUBS[yeq]
      (MATCH_MP IN_SUBRING_SUB (CONJ vb (CONJ ya yb)))))))) THEN
  SUBGOAL_THEN
   `(s:A->C) (ring_div k (ring_sub k a b) lam) = ring_0 fb`
   (LABEL_TAC "s0") THENL
   [USE_THEN "yeq" (SUBST1_TAC o SYM) THEN
    USE_THEN "ya" (fun ya -> USE_THEN "yb" (fun yb ->
     USE_THEN "sops" (fun so -> USE_THEN "sc" (fun sc ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP so (CONJ ya yb))] THEN
      USE_THEN "seq" SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
      ACCEPT_TAC(CONJUNCT2(MATCH_MP sc yb))))));
    ALL_TAC] THEN
  USE_THEN "yv" (fun yv -> USE_THEN "sz" (fun sz -> USE_THEN "s0" (fun s0 ->
    LABEL_TAC "cases" (EQ_MP (MATCH_MP sz yv) s0)))) THEN
  USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "dk" (fun dk ->
   USE_THEN "lk" (fun lk -> USE_THEN "ln" (fun ln ->
    LABEL_TAC "qa" (MATCH_MP ABSOLUTE_VALUE_DIV
      (CONJ fk (CONJ av (CONJ dk lk)))) THEN
    LABEL_TAC "lp" (MATCH_MP ABSOLUTE_VALUE_POS_LT
      (CONJ av (CONJ lk ln))) THEN
    LABEL_TAC "qk" (MATCH_MP RING_DIV (CONJ dk lk))))))) THEN
  SUBGOAL_THEN
   `(abv:A->real) (ring_div k (ring_sub k a b) lam) < &1` MP_TAC THENL
   [ASM_CASES_TAC `ring_div k (ring_sub k a b) (lam:A) = ring_0 k` THENL
     [POP_ASSUM SUBST1_TAC THEN
      USE_THEN "av" (fun av ->
        REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av; REAL_LT_01]);
      POP_ASSUM(LABEL_TAC "yn") THEN
      USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av ->
       USE_THEN "ub" (fun ub -> USE_THEN "qk" (fun qk ->
        USE_THEN "yn" (fun yn ->
         REWRITE_TAC[GSYM(CONJUNCT1(MATCH_MP
           ABSOLUTE_VALUE_VALUATION_UNIT_CASES
           (CONJ fk (CONJ av (CONJ ub (CONJ qk yn))))))]))))) THEN
      USE_THEN "yv" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cases" MP_TAC THEN
      USE_THEN "yn" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "qa" SUBST1_TAC THEN
  USE_THEN "lp" (fun lp ->
    REWRITE_TAC[MATCH_MP REAL_LT_LDIV_EQ lp; REAL_MUL_LID]));;

(* ------------------------------------------------------------------------- *)
(* The coordinates of an element of K0 with p-th power 1 are multiples of    *)
(* lam by elements of v.                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_COORDINATES = prove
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
     ==> !j. j < t
             ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) u j
                 IN ring_carrier k /\
                 ring_div k
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                      u j) lam IN v`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    LABEL_TAC "av" (el 2 ths) THEN LABEL_TAC "ub" (el 3 ths) THEN
    LABEL_TAC "fk" (el 10 ths))) THEN
  USE_THEN "av" (fun av -> USE_THEN "pp" (fun pp -> USE_THEN "pp0" (fun p0 ->
   USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
    USE_THEN "lamp" (fun lp ->
     LABEL_TAC "ln" (el 2 (CONJUNCTS
      (MATCH_MP ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS
        (CONJ av (CONJ pp (CONJ p0 (CONJ p1 (CONJ lk lp))))))))))))))  THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      USE_THEN "uk" (fun uk -> USE_THEN "up" (fun up ->
       let hyp z = CONJ c (CONJ g (CONJ a z)) in
       let fc = CONJUNCTS(MATCH_MP CURVE_COVER_K0_RADIUS_FACTS (hyp uk)) in
       LABEL_TAC "ku" (el 1 fc) THEN LABEL_TAC "bu" (el 4 fc) THEN
       LABEL_TAC "ru" (MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE
         (hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk (CONJ lp
           (CONJ bs (CONJ uk up)))))))))))))))))))))) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "ku" (fun ku -> USE_THEN "bu" (fun bu ->
   USE_THEN "ru" (fun ru -> USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av ->
    USE_THEN "ub" (fun ub -> USE_THEN "lamk" (fun lk ->
     USE_THEN "ln" (fun ln ->
     let dk = MATCH_MP ku jl in
     let le = MATCH_MP REAL_LE_TRANS (CONJ (MATCH_MP bu jl) ru) in
     REWRITE_TAC[dk] THEN
     ACCEPT_TAC(EQ_MP (REWRITE_RULE[ln] (MATCH_MP ABSOLUTE_VALUE_LE_UNIT_BALL
       (CONJ fk (CONJ av (CONJ ub (CONJ dk lk)))))) le)))))))))));;

(* ------------------------------------------------------------------------- *)
(* An element u of K0 with p-th power 1 is determined by the residues        *)
(* s (d_j(u) / lam), j < t.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_RESIDUE_INJECTIVE = prove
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
     group_pow (curve_pic0 (k,l) h) u' p = group_id (curve_pic0 (k,l) h) /\
     (!j. j < t
          ==> s (ring_div k
                  (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     u j) lam) =
              s (ring_div k
                  (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     u' j) lam))
     ==> u = u'`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up vk vp seq" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     ["fe",el 0 ths; "vs",el 1 ths; "av",el 2 ths; "ub",el 3 ths;
      "rp",el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 4 ths)))])) THEN
  USE_THEN "av" (fun av -> USE_THEN "pp" (fun pp -> USE_THEN "pp0" (fun p0 ->
   USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
    USE_THEN "lamp" (fun lp ->
     LABEL_TAC "ln" (el 2 (CONJUNCTS
      (MATCH_MP ABSOLUTE_VALUE_PRIME_ROOT_BOUNDS
        (CONJ av (CONJ pp (CONJ p0 (CONJ p1 (CONJ lk lp)))))))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      USE_THEN "uk" (fun uk -> USE_THEN "up" (fun up ->
       USE_THEN "vk" (fun vk -> USE_THEN "vp" (fun vp ->
        let lev z = CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0
                      (CONJ p1 (CONJ lk (CONJ lp (CONJ bs z))))))))) in
        LABEL_TAC "cu" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATES
          (lev (CONJ uk up))) THEN
        LABEL_TAC "cv" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATES
          (lev (CONJ vk vp))) THEN
        let ct =
         `!j. j < t
              ==> (abv:A->real) (ring_sub k
                    (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                       (t,(ys:num->C->bool),ts) u j)
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                       (t,ys,ts) u' j)) < abv lam` in
        LABEL_TAC "sep" (DISCH ct (MATCH_MP CURVE_COVER_K0_TORSION_SEPARATED
          (lev (CONJ uk (CONJ up (CONJ vk (CONJ vp (ASSUME ct))))))))
       )))))))))))))) THEN
  USE_THEN "sep" MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "cu" (fun cu -> USE_THEN "cv" (fun cv ->
   USE_THEN "seq" (fun seq -> USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
    USE_THEN "av" (fun av -> USE_THEN "ub" (fun ub -> USE_THEN "rp" (fun rp ->
     USE_THEN "lamk" (fun lk -> USE_THEN "ln" (fun ln ->
      let uj = MATCH_MP cu jl and vj = MATCH_MP cv jl in
      ACCEPT_TAC(MATCH_MP REGULAR_PROLONGATION_RESIDUE_EQ_SMALL
       (CONJ fe (CONJ vs (CONJ av (CONJ ub (CONJ rp (CONJ lk (CONJ ln
        (CONJ (CONJUNCT1 uj) (CONJ (CONJUNCT1 vj) (CONJ (CONJUNCT2 uj)
         (CONJ (CONJUNCT2 vj) (MATCH_MP seq jl)))))))))))))))))))))))));;

(* ------------------------------------------------------------------------- *)
(* The residues of an element u of K0 with p-th power 1: al j =              *)
(* s (d_j(u) / lam) are the polar parts of a function hh of vsp for which    *)
(* hh(xs e)^p - hh(xs e) does not depend on the node.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_RESIDUE_LAW = prove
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
     ==> ?hh. hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
              (!j. j < t
                   ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (ys j) (ring_mul fb (r1 (ts j)) hh) =
                       s (ring_div k
                           (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) u j) lam)) /\
              (!e. e < m
                   ==> ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs e) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           (xs e) hh) =
                       ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs 0) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                           (xs 0) hh))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base uk up" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    let rs = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS (CONJ c a)) in
    let cs = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS c) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     ["fe",el 0 ths; "vs",el 1 ths; "av",el 2 ths; "ub",el 3 ths;
      "rp",el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 4 ths)));
      "xf",el 15 rs; "isub",REWRITE_RULE[SUBSET] (el 0 cs);
      "iall",el 7 cs; "iev",el 8 cs;
      "cid",MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)])) THEN
  SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` (LABEL_TAC "s0") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `ring_0 k:A`]
     REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[RING_0];
        USE_THEN "av" (fun av ->
          REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av; REAL_LT_01])];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      USE_THEN "uk" (fun uk -> USE_THEN "up" (fun up ->
       let hyp z = CONJ c (CONJ g (CONJ a z)) in
       let lev z = hyp (CONJ pp (CONJ p2 (CONJ p0 (CONJ p1 (CONJ lk
                     (CONJ lp (CONJ bs z))))))) in
       let ru = MATCH_MP CURVE_COVER_K0_TORSION_RADIUS_LE
                  (lev (CONJ uk up)) in
       LABEL_TAC "polz" (CONJUNCT2(MATCH_MP CURVE_COVER_POLAR_PARTS
         (CONJ c (CONJ g a)))) THEN
       LABEL_TAC "lv1" (PURE_REWRITE_RULE[up] (CONJUNCT2
         (MATCH_MP CURVE_COVER_K0_LEVEL_ONE
           (lev (CONJ uk ru))))))))))))))))) THEN
  USE_THEN "lv1" (X_CHOOSE_THEN `hh:C` (X_CHOOSE_THEN `hh':C`
   (X_CHOOSE_THEN `c0:C` (CONJUNCTS_THEN2 (LABEL_TAC "hv")
    (CONJUNCTS_THEN2 (LABEL_TAC "hv'") (CONJUNCTS_THEN2 (LABEL_TAC "c0i")
     (CONJUNCTS_THEN2 (LABEL_TAC "pol") (LABEL_TAC "node")))))))) THEN
  EXISTS_TAC `hh:C` THEN
  USE_THEN "hv" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP pol jl))));
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh':C) IN IMAGE (s:A->C) v` (LABEL_TAC "hc") THENL
   [USE_THEN "polz" MATCH_MP_TAC THEN
    USE_THEN "hv'" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
     USE_THEN "cid" (fun cid ->
      REWRITE_TAC[CONJUNCT2(MATCH_MP pol jl); MATCH_MP cid jl]))) THEN
    REWRITE_TAC[ring_div] THEN
    USE_THEN "lamk" (fun lk -> REWRITE_TAC[MATCH_MP RING_MUL_LZERO
      (MATCH_MP RING_INV (ISPEC `p:num` (MATCH_MP RING_POW lk)))]) THEN
    USE_THEN "s0" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
  USE_THEN "le" (fun le -> LABEL_TAC "l0"
    (MATCH_MP (ARITH_RULE `e < m ==> 0 < m`) le)) THEN
  USE_THEN "le" (fun le -> USE_THEN "l0" (fun l0 ->
   USE_THEN "node" (fun node ->
   USE_THEN "xf" (fun xf -> USE_THEN "iev" (fun iev -> USE_THEN "hc" (fun hc ->
    let cst z = CONJUNCT2(MATCH_MP (CONJUNCT1(MATCH_MP iev
                  (CONJUNCT1(MATCH_MP xf z)))) hc) in
    MP_TAC(TRANS (SYM(MATCH_MP node le)) (TRANS (cst le)
      (TRANS (SYM(cst l0)) (MATCH_MP node l0)))))))))) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_ADD_RCANCEL THEN
  USE_THEN "isub" (fun isub -> USE_THEN "iall" (fun iall ->
   USE_THEN "c0i" (fun c0i ->
    let evc y = MATCH_MP isub (ISPECL [y; `hh:C`] iall) in
    let ec y = MATCH_MP RING_SUB
      (CONJ (ISPEC `p:num` (MATCH_MP RING_POW (evc y))) (evc y)) in
    REWRITE_TAC[ec `(xs:num->C->bool) e`; ec `(xs:num->C->bool) 0`;
                MATCH_MP isub c0i]))));;

(* ------------------------------------------------------------------------- *)
(* The count of the p-torsion of K0: at most p^t elements (the residue       *)
(* vectors lie in a set of that size and determine the element).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_CARD_LE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam.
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
     ring_neg fb (ring_1 fb)
     ==> FINITE {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
         (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h)} /\
         CARD {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h)} <= p EXP t`,
  let card_lemma = prove
   (`!(t:Y->bool) n.
        t HAS_SIZE n
        ==> !(f:X->Y) s.
              (!x. x IN s ==> f x IN t) /\
              (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
              ==> FINITE s /\ CARD s <= n`,
    REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ft") (LABEL_TAC "ct")) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "into") (LABEL_TAC "inj")) THEN
    SUBGOAL_THEN `IMAGE (f:X->Y) s SUBSET t` (LABEL_TAC "sub") THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "into" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "sub" (fun sub -> USE_THEN "ft" (fun ft ->
      LABEL_TAC "fi" (MATCH_MP FINITE_SUBSET (CONJ ft sub)))) THEN
    USE_THEN "inj" (fun inj -> USE_THEN "fi" (fun fi ->
      LABEL_TAC "fs" (EQ_MP (MATCH_MP FINITE_IMAGE_INJ_EQ inj) fi))) THEN
    USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "inj" (fun inj -> USE_THEN "fs" (fun fs ->
      SUBST1_TAC(SYM(MATCH_MP CARD_IMAGE_INJ (CONJ inj fs))))) THEN
    USE_THEN "ct" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ft" ACCEPT_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2n pp0 pp1 lamk lamp base" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      let lev z = CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0
                    (CONJ p1 (CONJ lk (CONJ lp (CONJ bs z))))))))) in
      let chp = EQ_MP (SYM(MATCH_MP CURVE_COVER_RESIDUE_CHAR (CONJ c pp)))
                  p1 in
      let ut =
       `(u:(B->bool)frag->bool) IN
        curve_cover_k0 (k,l) (h:A->B) v ((fb:C ring),s) (dom1,pm1)
          (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
        group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)`
      and wt =
       `(u:(B->bool)frag->bool) IN
        curve_cover_k0 (k,l) (h:A->B) v ((fb:C ring),s) (dom1,pm1)
          (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
        group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h) /\
        (u':(B->bool)frag->bool) IN
        curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
          (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
        group_pow (curve_pic0 (k,l) h) u' p = group_id (curve_pic0 (k,l) h) /\
        (!j. j < t
             ==> (s:A->C) (ring_div k
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                      (t,(ys:num->C->bool),ts) u j) lam) =
                 s (ring_div k
                   (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                      (t,ys,ts) u' j) lam))` in
      LABEL_TAC "law" (GEN `u:(B->bool)frag->bool` (DISCH ut
        (MATCH_MP CURVE_COVER_K0_TORSION_RESIDUE_LAW (lev (ASSUME ut))))) THEN
      LABEL_TAC "inj" (GENL
        [`u:(B->bool)frag->bool`; `u':(B->bool)frag->bool`] (DISCH wt
          (MATCH_MP CURVE_COVER_K0_TORSION_RESIDUE_INJECTIVE
            (lev (ASSUME wt))))) THEN
      MATCH_MP_TAC(MATCH_MP card_lemma
       (MATCH_MP CURVE_COVER_FROBENIUS_FIXED_SIZE
         (CONJ c (CONJ g (CONJ a (CONJ pp chp)))))))))))))))) THEN
  EXISTS_TAC
   `\(u:(B->bool)frag->bool) (j:num).
        if j < t
        then (s:A->C) (ring_div k
               (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                  (t,(ys:num->C->bool),ts) u j) lam)
        else ring_0 fb` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:(B->bool)frag->bool` THEN DISCH_THEN(LABEL_TAC "ut") THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "ut" (fun ut -> USE_THEN "law" (fun law ->
      X_CHOOSE_THEN `hh:C` (CONJUNCTS_THEN2 (LABEL_TAC "hv")
        (CONJUNCTS_THEN2 (LABEL_TAC "pol") (LABEL_TAC "node")))
       (MATCH_MP law ut))) THEN
    EXISTS_TAC `hh:C` THEN
    USE_THEN "hv" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "node" ACCEPT_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "pol" (fun pol ->
      ACCEPT_TAC(MATCH_MP pol jl)));
    MAP_EVERY X_GEN_TAC
     [`u:(B->bool)frag->bool`; `u':(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ut") (CONJUNCTS_THEN2
     (LABEL_TAC "vt") (LABEL_TAC "feq"))) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "ut" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "vt" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "feq" (fun th -> MP_TAC(BETA_RULE(AP_THM th `j:num`))) THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A coordinate automorphism (sg,tg) that fixes lam and acts trivially on    *)
(* the residues fixes every element of K0 with p-th power 1: the image has   *)
(* the same residues.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam sg tg u.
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
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts) (sg,tg)
         /\ tg lam = lam /\
     (!c. c IN ring_carrier k ==> (tg c IN v <=> c IN v)) /\
     (!c. c IN v ==> s (tg c) = s c) /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h)
     ==> IMAGE (frag_extend (frag_of o IMAGE (sg))) (u) = u`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "cov g0 dat pp p2n pp0 pp1 lamk lamp base aut tgl tgv tgs uk up" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_FIBRE_FACTS (CONJ c a)) in
    LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "fk" (el 10 ths))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "uk" (fun uk ->
    LABEL_TAC "uc" (MATCH_MP (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBGROUP_OF_IMP_SUBSET
        (MATCH_MP CURVE_COVER_K0_SUBGROUP c))) uk))) THEN
  USE_THEN "aut" (fun aut -> USE_THEN "fe" (fun fe -> USE_THEN "fk" (fun fk ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I
               [curve_cover_coordinate_automorphism] aut) in
    LABEL_TAC "hom" (MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM
      (CONJ fe (CONJ (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
    LABEL_TAC "tdiv" (MATCH_MP FIELD_HOMOMORPHISM_DIV
      (CONJ fk (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
        (GEN_REWRITE_RULE I [ring_automorphism] (el 1 ths)))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "aut" (fun aut -> USE_THEN "uk" (fun uk ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
               (CONJ c (CONJ g (CONJ a (CONJ aut uk))))) in
    LABEL_TAC "vk" (el 0 ths) THEN LABEL_TAC "vco" (el 2 ths)))))) THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B))
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) u) p =
    group_id (curve_pic0 (k,l) h)`
   (LABEL_TAC "vp") THENL
   [USE_THEN "hom" (fun hom -> USE_THEN "uc" (fun uc ->
    USE_THEN "up" (fun up ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hom) uc); up;
        el 1 (CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] hom))])));
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2n" (fun p2 -> USE_THEN "pp0"
    (fun p0 -> USE_THEN "pp1" (fun p1 -> USE_THEN "lamk" (fun lk ->
     USE_THEN "lamp" (fun lp -> USE_THEN "base" (fun bs ->
      USE_THEN "uk" (fun uk -> USE_THEN "up" (fun up ->
       USE_THEN "vk" (fun vk -> USE_THEN "vp" (fun vp ->
        let lev z = CONJ c (CONJ g (CONJ a (CONJ pp (CONJ p2 (CONJ p0
                      (CONJ p1 (CONJ lk (CONJ lp (CONJ bs z))))))))) in
        let ct =
         `!j. j < t
              ==> (s:A->C) (ring_div k
                    (curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                       (t,(ys:num->C->bool),ts)
                       (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) u) j)
                    lam) =
                  s (ring_div k
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                       (t,ys,ts) u j) lam)` in
        LABEL_TAC "cu" (MATCH_MP CURVE_COVER_K0_TORSION_COORDINATES
          (lev (CONJ uk up))) THEN
        MATCH_MP_TAC(DISCH ct
         (MATCH_MP CURVE_COVER_K0_TORSION_RESIDUE_INJECTIVE
           (lev (CONJ vk (CONJ vp (CONJ uk (CONJ up (ASSUME ct))))))))
       )))))))))))))) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "vco" (fun vco -> USE_THEN "cu" (fun cu ->
   USE_THEN "tdiv" (fun tdiv -> USE_THEN "lamk" (fun lk ->
    USE_THEN "tgl" (fun tgl -> USE_THEN "tgs" (fun tgs ->
     let uj = MATCH_MP cu jl in
     let dv = MATCH_MP tdiv (CONJ (CONJUNCT1 uj) lk) in
     REWRITE_TAC[MATCH_MP vco jl] THEN
     MP_TAC(MATCH_MP tgs (CONJUNCT2 uj)) THEN
     REWRITE_TAC[dv; tgl]))))))));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_k0_levels_saved_interface;;
type_invention_error := mg_cover_k0_levels_saved_tie;;
