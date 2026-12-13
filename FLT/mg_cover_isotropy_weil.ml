(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE GOOD TORSION AT RESIDUE *)
(* GENUS 0 IS ISOTROPIC FOR THE WEIL PAIRING.                                *)
(*                                                                           *)
(* The setting of FLT/mg_cover_isotropy_base.ml: a covering with two         *)
(* components of a curve over an algebraically closed field k of             *)
(* characteristic 0 whose residue curve fb has genus 0, J = curve_pic0       *)
(* (k,l) h, J[n] the classes killed by n and G[n] the good classes killed by *)
(* n, for n not 0 in fb. Let ig be a set of inertial maps of the covering    *)
(* (pairs (sg,tg)) such that a fixed power of every class of J of order      *)
(* prime to the residue characteristic that ig fixes is good. Then           *)
(*     e u u' = 1 for all u, u' in G[n]                                      *)
(* for every divisorial Weil pairing e of the level n (CURVE_COVER_GOOD_     *)
(* TORSION_ISOTROPIC). The steps, with F the classes of J[N] that ig fixes:  *)
(*  1. CURVE_COVER_INERT_DISPLACEMENT_ORTHOGONAL: e (sg x / x) y = 1 for an  *)
(*     inertial map sg, x in J[N] and y in J[N] fixed by sg.                 *)
(*  2. CURVE_COVER_FIXED_TORSION_CARD_LE: CARD F <= CARD G[N] * c^(2 genus)  *)
(*     if the c-th powers of the classes of F are good.                      *)
(*  3. CURVE_COVER_INERT_ORTHOGONAL_FIXED: sg fixes the classes of J[N]      *)
(*     orthogonal to a set that holds the displacements sg x / x;            *)
(*     CURVE_COVER_GOOD_ORTHOGONAL_SUBGROUP: the classes of G[N] orthogonal  *)
(*     to a set of classes of J[N] are a subgroup.                           *)
(*  4. CURVE_COVER_GOOD_TORSION_INDEX_POW: the subgroup f1 of the classes of *)
(*     G[N] orthogonal to F has index at most c^(2 (m - 1)) in G[N]: for     *)
(*     some d below that bound, a divisor of N^(m - 1), e (y^d) z = 1 for y  *)
(*     in G[N] and z in F (the count CARD G[N]^2 = CARD J[N] enters here).   *)
(*  5. The theorem, at the level N = n * n^b, b = c^(2 (m - 1)), by the      *)
(*     divisibility of the good classes and the change of level of the       *)
(*     pairing.                                                              *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and type_invention_error at its end.                        *)
(* ========================================================================= *)

let mg_cover_isotropy_weil_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_isotropy_base.ml";;
type_invention_error := true;;

let mg_cover_isotropy_weil_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE DISPLACEMENTS OF AN INERTIAL MAP ARE ORTHOGONAL TO ITS FIXED       *)
(* CLASSES.                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For an inertial map (sg,tg), n not 0 in the residue field, x and y in     *)
(* J[n] with sg y = y: e (sg x / x) y = 1. (e (sg x) (sg y) = tg (e x y) =   *)
(* e x y, the value being an n-th root of unity.)                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_DISPLACEMENT_ORTHOGONAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n e x y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_divisorial_weil_pairing (k,l) h n e /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
     y IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h) /\
     IMAGE (frag_extend (frag_of o IMAGE sg)) y = y
     ==> e (group_div (curve_pic0 (k,l) h)
              (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x) y = ring_1 k`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let x = `x:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool`
  and dx = `dx:(B->bool)frag->bool`
  and phx = `(ph:((B->bool)frag->bool)->(B->bool)frag->bool) x` in
  let field_one = prove
   (`!r (a:A) b. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                 ~(b = ring_0 r) /\ ring_mul r a b = b ==> a = ring_1 r`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut nn pe xc xt yc yt yf" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fe" (CONJUNCT1
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)) THEN
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 3 c]) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  USE_THEN "aut" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c]) THEN
  MP_TAC(ISPECL (pvs @ [`sg:B->B`; `tg:A->A`])
    CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ph = IMAGE (frag_extend (frag_of o IMAGE (sg:B->B)))` THEN
  INTRO_TAC "phc pht phs phe" THEN
  MP_TAC(ISPECL (pvs @ [x; y])
    CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(el 4 pvs,phx),y),
                      mk_comb(mk_comb(el 4 pvs,x),y)))
  (LABEL_TAC "inv") THENL
   [USE_THEN "phe" (MP_TAC o SPECL [x; y]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "yf" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "cov" (fun cov -> USE_THEN "aut" (fun aut ->
      USE_THEN "nn" (fun nn -> MATCH_MP_TAC(MATCH_MP
        CURVE_COVER_INERT_ROOT_OF_UNITY (CONJ cov (CONJ aut nn)))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:((B->bool)frag->bool)->(B->bool)frag->bool) x IN
    group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
    group_pow (curve_pic0 (k,l) h) (ph x) n = group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k:A ring,l:B ring) h)
      ((ph:((B->bool)frag->bool)->(B->bool)frag->bool) x) x IN
    group_carrier(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h)
      (group_div (curve_pic0 (k,l) h) (ph x) x) n =
    group_id(curve_pic0 (k,l) h) /\
    group_mul (curve_pic0 (k,l) h)
      (group_div (curve_pic0 (k,l) h) (ph x) x) x = ph x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
      CURVE_PIC0_TORSION_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`curve_pic0 (k:A ring,l:B ring) (h:A->B)`;
      `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
            group_pow (curve_pic0 (k,l) h) x n =
            group_id(curve_pic0 (k,l) h)}`; phx; x] IN_SUBGROUP_DIV) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RID; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC
   `dx = group_div (curve_pic0 (k:A ring,l:B ring) (h:A->B))
           ((ph:((B->bool)frag->bool)->(B->bool)frag->bool) x) x` THEN
  MP_TAC(ISPECL (pvs @ [dx; y]) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC field_one THEN
  EXISTS_TAC (mk_comb(mk_comb(el 4 pvs,x),y)) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (pvs @ [dx; x; y])
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* 2. THE FIXED CLASSES AGAINST THE GOOD CLASSES.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the c-th power of every class of J[n] that ig fixes is good, c not 0,  *)
(* the fixed classes of J[n] are at most c^(2 genus) times as many as the    *)
(* good ones: the c-th power maps them into G[n], and two with the same      *)
(* image differ by a class killed by c (GROUP_FIBRES_CARD_LE of FLT/         *)
(* mg_cover_lift.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_TORSION_CARD_LE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (ig:(B->B)#(A->A)->bool) c n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\ ~(c = 0) /\ ~(n = 0) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (group_pow (curve_pic0 (k,l) h) x c))
     ==> FINITE {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                     group_pow (curve_pic0 (k,l) h) x n =
                     group_id(curve_pic0 (k,l) h) /\
                     (!sg tg. (sg,tg) IN ig
                              ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x =
                                  x)} /\
         CARD {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h) /\
                   (!sg tg. (sg,tg) IN ig
                            ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x =
                                x)} <=
         CARD {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) x /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h)} *
         c EXP (2 * curve_genus (k,l) h)`,
  let x = `x:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch c0 n0 fx" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th)) THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_CURVE_PIC0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PIC0_TORSION_CARD) THEN
  MP_TAC(INST [`c:num`,`n:num`] (SPEC_ALL CURVE_COVER_PIC0_TORSION_CARD)) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "cc")) THEN
  DISCH_THEN(LABEL_TAC "nf" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k:A ring,l:B ring) (h:A->B)`;
    `\x:(B->bool)frag->bool.
        group_pow (curve_pic0 (k:A ring,l:B ring) (h:A->B)) x c`;
    `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)}`;
    `{x | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
            (fb:C ring,s) (dom1,pm1) (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id(curve_pic0 (k,l) h)}`;
    `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
          group_pow (curve_pic0 (k,l) h) x c =
          group_id(curve_pic0 (k,l) h)}`] GROUP_FIBRES_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id(curve_pic0 (k,l) h)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    X_GEN_TAC x THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
    MAP_EVERY X_GEN_TAC [x; y] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV];
      ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                   GSYM GROUP_INV_POW; GROUP_MUL_RINV; GROUP_POW]]]);;

(* ========================================================================= *)
(* 3. THE ORTHOGONAL OF THE DISPLACEMENTS IS FIXED.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For an inertial map (sg,tg) and n not 0 in the residue field: if sg x / x *)
(* lies in a set f for every x in J[n], then sg fixes every class of J[n]    *)
(* that is orthogonal to f (CURVE_WEIL_ORTHOGONAL_SEMILINEAR of FLT/         *)
(* mg_weil_orth.ml with the exponent 1: tg fixes the n-th roots of unity).   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_ORTHOGONAL_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n e f u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_divisorial_weil_pairing (k,l) h n e /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
          ==> group_div (curve_pic0 (k,l) h)
                (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x IN f) /\
     u IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
     (!a. a IN f ==> e u a = ring_1 k)
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u = u`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch aut nn pe disp uc ut uo" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "ch" (fun ch ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP CURVE_COVER_WEIL_SETTING (CONJ cov ch))))) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  USE_THEN "aut" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `f:((B->bool)frag->bool)->bool`; `sg:B->B`; `tg:A->A`; `1`;
    `u:(B->bool)frag->bool`] CURVE_WEIL_ORTHOGONAL_SEMILINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM group_div] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
    USE_THEN "cov" (fun cov -> USE_THEN "aut" (fun aut ->
      USE_THEN "nn" (fun nn -> MATCH_MP_TAC(MATCH_MP
        CURVE_COVER_INERT_ROOT_OF_UNITY (CONJ cov (CONJ aut nn)))))) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* The good classes killed by n that are orthogonal to a set fs of classes   *)
(* killed by n form a subgroup.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_ORTHOGONAL_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n e fs.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_divisorial_weil_pairing (k,l) h n e /\
     (!z. z IN fs
          ==> z IN group_carrier(curve_pic0 (k,l) h) /\
              group_pow (curve_pic0 (k,l) h) z n =
              group_id(curve_pic0 (k,l) h))
     ==> {a | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) a /\
              group_pow (curve_pic0 (k,l) h) a n =
              group_id(curve_pic0 (k,l) h) /\
              !z. z IN fs ==> e a z = ring_1 k}
         subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov pe ft" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fe" (CONJUNCT1
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)) THEN
    LABEL_TAC "gsub" (MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP th) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th)) THEN
  SUBGOAL_THEN
   `{a | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) a /\
         group_pow (curve_pic0 (k,l) h) a n =
         group_id(curve_pic0 (k,l) h) /\
         !z. z IN (fs:((B->bool)frag->bool)->bool)
             ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) a z =
                 ring_1 k} =
    {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x}
    INTER
    {u | u IN group_carrier(curve_pic0 (k,l) h) /\
         group_pow (curve_pic0 (k,l) h) u n =
         group_id(curve_pic0 (k,l) h) /\
         !a. a IN fs ==> e u a = ring_1 k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `a:(B->bool)frag->bool` THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_WEIL_ORTHOGONAL_SUBGROUP THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. THE INDEX: A BOUNDED POWER OF EVERY CLASS OF G[n] IS ORTHOGONAL TO THE *)
(* FIXED CLASSES.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let the c-th power of every class of J[n] that ig fixes be good, c not 0. *)
(* Then for some d <= c^(2 (m - 1)) that divides n^(m - 1): e (y^d) z = 1    *)
(* for every y in G[n] and every z in J[n] that ig fixes. Proof: let f1 be   *)
(* the subgroup of the classes of G[n] orthogonal to the fixed classes F of  *)
(* J[n]. It holds the displacements sg x / x (section 1), so its orthogonal  *)
(* lies in F (section 3), and CARD J[n] <= CARD f1 * CARD F (CURVE_WEIL_     *)
(* ORTHOGONAL_CARD_LE of FLT/mg_weil_card.ml) <= CARD f1 * CARD G[n] *       *)
(* c^(2 (m - 1)) (section 2); with CARD J[n] = CARD G[n]^2 (the count) the   *)
(* index of f1 in G[n] is at most c^(2 (m - 1)).                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_TORSION_INDEX_POW =
  let arith = prove
   (`!a f t x b. a * a <= f * t /\ t <= x /\ x <= a * b /\ ~(a = 0)
                 ==> a <= b * f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `a * a <= a * (b * f)` MP_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `f * t:num` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [AC MULT_AC `a * (b * f) = f * (a * b):num`]
      THEN REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]]) in
  let jg = `curve_pic0 (k:A ring,l:B ring) (h:A->B)`
  and y = `y:(B->bool)frag->bool` and z = `z:(B->bool)frag->bool` in
  let tset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}`
  and gset =
   `{x | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}`
  and fset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h) /\
         (!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                  ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)}`
  and f1 =
   `{a | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) a /\
         group_pow (curve_pic0 (k,l) h) a n =
         group_id(curve_pic0 (k,l) h) /\
         !z. z IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) z n =
             group_id(curve_pic0 (k,l) h) /\
             (!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) z = z)
             ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) a z =
                 ring_1 k}` in
  let sty = `:((B->bool)frag->bool)->bool` in
  let at tm = subst [f1,mk_var("fo",sty); gset,mk_var("gs",sty);
                     tset,mk_var("ts",sty); fset,mk_var("fs",sty)] tm in
  prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (ig:(B->B)#(A->A)->bool) c n e.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1)
                    (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     ~(c = 0) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (group_pow (curve_pic0 (k,l) h) x c)) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_divisorial_weil_pairing (k,l) h n e
     ==> ?d. ~(d = 0) /\ d <= c EXP (2 * (m - 1)) /\
             d divides n EXP (m - 1) /\
             !y z. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) y /\
                   group_pow (curve_pic0 (k,l) h) y n =
                   group_id(curve_pic0 (k,l) h) /\
                   z IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) z n =
                   group_id(curve_pic0 (k,l) h) /\
                   (!sg tg. (sg,tg) IN ig
                            ==> IMAGE (frag_extend (frag_of o IMAGE sg)) z =
                                z)
                   ==> e (group_pow (curve_pic0 (k,l) h) y d) z = ring_1 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch g0 ine c0 fx nn pe" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "ch" (fun ch ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP CURVE_COVER_WEIL_SETTING (CONJ cov ch))))) THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "n0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "gsub" (MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP th) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th)) THEN
  SUBGOAL_THEN (mk_comb(`abelian_group:((B->bool)frag->bool)group->bool`,jg))
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_CURVE_PIC0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_GENUS_ZERO_TORSION_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gen") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "gc")) (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "tf") (LABEL_TAC "tc"))
     (LABEL_TAC "sq")))) THEN
  (* f1 is a subgroup *)
  MP_TAC(REWRITE_RULE[IN_ELIM_THM]
   (INST [fset,mk_var("fs",sty)]
     (SPEC_ALL CURVE_COVER_GOOD_ORTHOGONAL_SUBGROUP))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; DISCH_THEN(LABEL_TAC "f1s")] THEN
  (* f1 holds the displacements *)
  SUBGOAL_THEN (at
   `!sg tg x. (sg,tg) IN (ig:(B->B)#(A->A)->bool) /\
              x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id(curve_pic0 (k,l) h)
              ==> group_div (curve_pic0 (k,l) h)
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x IN
                  (fo:((B->bool)frag->bool)->bool)`)
  (LABEL_TAC "disp") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "ine" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(SPEC_ALL CURVE_COVER_KERNEL_INERT_MONODROMY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
    X_GEN_TAC z THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sg:B->B`; `tg:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(INST [z,y]
     (SPEC_ALL CURVE_COVER_INERT_DISPLACEMENT_ORTHOGONAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the orthogonal of f1 is fixed *)
  SUBGOAL_THEN (at
   `!u. u IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN (fo:((B->bool)frag->bool)->bool)
             ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u a =
                 ring_1 k)
        ==> !sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                    ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u = u`)
  (LABEL_TAC "ofix") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ine" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(INST [f1,`f:((B->bool)frag->bool)->bool`]
     (SPEC_ALL CURVE_COVER_INERT_ORTHOGONAL_FIXED)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN USE_THEN "disp" MATCH_MP_TAC THEN
    EXISTS_TAC `tg:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the counts, with a primitive n-th root of unity *)
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`; f1; `zeta:A`]
    CURVE_WEIL_ORTHOGONAL_CARD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "tc" (fun tc ->
    let th' = REWRITE_RULE[tc; MULT_2; EXP_ADD] th in
    LABEL_TAC "f1f" (CONJUNCT1 th') THEN LABEL_TAC "cle" (CONJUNCT2 th')))
  THEN
  MP_TAC(SPEC_ALL CURVE_COVER_FIXED_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fxf") (LABEL_TAC "fle")) THEN
  SUBGOAL_THEN (at
   `CARD {u | u IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
              group_pow (curve_pic0 (k,l) h) u n =
              group_id(curve_pic0 (k,l) h) /\
              !a. a IN (fo:((B->bool)frag->bool)->bool)
                  ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
                        u a = ring_1 k} <=
    CARD (fs:((B->bool)frag->bool)->bool)`)
  (LABEL_TAC "ole") THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `u:(B->bool)frag->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ofix" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n EXP (m - 1)`; at `CARD (fo:((B->bool)frag->bool)->bool)`;
    at `CARD {u | u IN group_carrier(curve_pic0 (k:A ring,l:B ring)
                                       (h:A->B)) /\
                  group_pow (curve_pic0 (k,l) h) u n =
                  group_id(curve_pic0 (k,l) h) /\
                  !a. a IN (fo:((B->bool)frag->bool)->bool)
                      ==> (e:((B->bool)frag->bool)->
                             ((B->bool)frag->bool)->A) u a = ring_1 k}`;
    at `CARD (fs:((B->bool)frag->bool)->bool)`;
    `c EXP (2 * (m - 1))`] arith) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN(LABEL_TAC "ix") THEN
  (* the index of f1 in G[n] *)
  USE_THEN "cov" (fun th -> LABEL_TAC "gss" (SPEC `n:num`
    (MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP th))) THEN
  MP_TAC(ISPECL [jg; gset; f1; `c EXP (2 * (m - 1))`]
    ABELIAN_SUBGROUP_INDEX_BOUND_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dp"))))) THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [y; z] THEN STRIP_TAC THEN
  USE_THEN "dp" (MP_TAC o SPEC y) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC z o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. ISOTROPY.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE GOOD CLASSES KILLED BY n ARE ISOTROPIC, for every n that is not 0 in  *)
(* the residue field. Proof: let b = c^(2 (m - 1)) and N = n * n^b. The      *)
(* number d of section 4 at the level N divides N^(m - 1) and is at most b,  *)
(* so it divides n^b. Let u, u' be in G[n]; take good x, x' with x^(n^b) =   *)
(* u, x'^(n^b) = u' (the good classes are divisible: CURVE_COVER_TORSION_    *)
(* GENUS_ZERO of FLT/mg_cover_lift.ml); they lie in G[N]. Then u' is         *)
(* the d-th power of a class of G[N], and x is fixed by ig (CURVE_COVER_     *)
(* INERT_TORSION_FIXED of FLT/mg_cover_group.ml): e_N u' x = 1, so           *)
(* e_N x u' = 1, and e_N x u' = e_n (x^(n^b)) u' = e_n u u' by the change of *)
(* level (CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEVEL of FLT/                    *)
(* curveweilpair.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_TORSION_ISOTROPIC = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (ig:(B->B)#(A->A)->bool) n e.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1)
                    (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (?c. ~(c = 0) /\
          !j x. ~(ring_of_num fb j = ring_0 fb) /\
                x IN group_carrier(curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) x j =
                group_id(curve_pic0 (k,l) h) /\
                (!sg tg. (sg,tg) IN ig
                         ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
                ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                      (dom2,pm2) (group_pow (curve_pic0 (k,l) h) x c)) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_divisorial_weil_pairing (k,l) h n e
     ==> !u u'. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                  (dom2,pm2) u /\
                group_pow (curve_pic0 (k,l) h) u n =
                group_id(curve_pic0 (k,l) h) /\
                curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                  (dom2,pm2) u' /\
                group_pow (curve_pic0 (k,l) h) u' n =
                group_id(curve_pic0 (k,l) h)
                ==> e u u' = ring_1 k`,
  let jg = `curve_pic0 (k:A ring,l:B ring) (h:A->B)` in
  let u = `u:(B->bool)frag->bool` and u' = `u':(B->bool)frag->bool`
  and x = `x:(B->bool)frag->bool` and x' = `x':(B->bool)frag->bool`
  and w = `w:(B->bool)frag->bool` in
  let e2 = `e2:((B->bool)frag->bool)->((B->bool)frag->bool)->A` in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch g0 ine fxe nn pe" THEN
  MAP_EVERY X_GEN_TAC [u; u'] THEN INTRO_TAC "ug ut vg vt" THEN
  REMOVE_THEN "fxe" (X_CHOOSE_THEN `c:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "c0") (LABEL_TAC "fx"))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "ch" (fun ch ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP CURVE_COVER_WEIL_SETTING (CONJ cov ch))))) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 7 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    LABEL_TAC "gpow" (MATCH_MP CURVE_COVER_GOOD_CLASS_POW th)) THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "n0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  ABBREV_TAC `b = c EXP (2 * (m - 1))` THEN
  SUBGOAL_THEN
   `~(ring_of_num fb (n EXP b) = ring_0 (fb:C ring)) /\
    ~(ring_of_num fb (n * n EXP b) = ring_0 fb)`
  (CONJUNCTS_THEN2 (LABEL_TAC "nb") (LABEL_TAC "nN")) THENL
   [ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; FIELD_MUL_EQ_0;
                 FIELD_POW_EQ_0; RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  (* a pairing of the level N and the number d *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n * n EXP b`]
    CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN e2 (LABEL_TAC "pe2")) THEN
  MP_TAC(INST [`n * n EXP b`,`n:num`;
               e2,`e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`]
   (SPEC_ALL CURVE_COVER_GOOD_TORSION_INDEX_POW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "fx" MATCH_MP_TAC THEN EXISTS_TAC `n * n EXP b` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (LABEL_TAC "d0")
   (CONJUNCTS_THEN2 (LABEL_TAC "db") (CONJUNCTS_THEN2 (LABEL_TAC "dd")
     (LABEL_TAC "dp"))))) THEN
  (* good roots x, x' of u, u' of the exponent n^b *)
  USE_THEN "cov" (fun cov -> USE_THEN "ch" (fun ch ->
    USE_THEN "nb" (fun nb -> USE_THEN "g0" (fun g0 ->
      LABEL_TAC "root" (el 5 (CONJUNCTS(MATCH_MP
       (INST [`n EXP b`,`n:num`] (SPEC_ALL CURVE_COVER_TORSION_GENUS_ZERO))
       (CONJ cov (CONJ ch (CONJ nb g0)))))))))) THEN
  USE_THEN "root" (fun th -> USE_THEN "ug" (fun ug ->
    X_CHOOSE_THEN x (CONJUNCTS_THEN2 (LABEL_TAC "xg") (LABEL_TAC "xu"))
     (MATCH_MP th ug))) THEN
  USE_THEN "root" (fun th -> USE_THEN "vg" (fun vg ->
    X_CHOOSE_THEN x' (CONJUNCTS_THEN2 (LABEL_TAC "yg") (LABEL_TAC "yu"))
     (MATCH_MP th vg))) THEN
  SUBGOAL_THEN
   (list_mk_conj (map (fun t -> mk_comb(mk_comb(
      `(IN):((B->bool)frag->bool)->(((B->bool)frag->bool)->bool)->bool`,t),
      mk_comb(`group_carrier:((B->bool)frag->bool)group->
                 ((B->bool)frag->bool)->bool`,jg))) [x; x'; u; u']))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k:A ring,l:B ring) (h:A->B)) x (n * n EXP b) =
    group_id(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) x' (n * n EXP b) =
    group_id(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) u' (n * n EXP b) =
    group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL];
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL];
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]];
    ALL_TAC] THEN
  (* u' is the d-th power of a class w of G[N] *)
  SUBGOAL_THEN
   `?w. curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
          (fb:C ring,s) (dom1,pm1) (dom2,pm2) w /\
        group_pow (curve_pic0 (k,l) h) w (n * n EXP b) =
        group_id(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) w d = u'`
  (X_CHOOSE_THEN w (CONJUNCTS_THEN2 (LABEL_TAC "wg")
    (CONJUNCTS_THEN2 (LABEL_TAC "wt") (LABEL_TAC "wd")))) THENL
   [SUBGOAL_THEN `d divides n EXP b` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_EXP_OF_BOUND THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `SUC b * (m - 1)` THEN REWRITE_TAC[EXP_MULT; EXP] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` (fun dr ->
      EXISTS_TAC (mk_comb(mk_comb(mk_comb(
        `group_pow:((B->bool)frag->bool)group->((B->bool)frag->bool)->
           num->((B->bool)frag->bool)`,jg),x'),`r:num`)) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "gpow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
        MP_TAC(ISPECL [jg; x'; `n * n EXP b`; `r:num`] GROUP_POW_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GROUP_POW_ID];
        ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
        REWRITE_TAC[SYM dr] THEN ASM_REWRITE_TAC[]]));
    ALL_TAC] THEN
  (* x is fixed by ig, so e2 u' x = 1 *)
  SUBGOAL_THEN
   `!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
            ==> IMAGE (frag_extend (frag_of o IMAGE sg))
                      (x:(B->bool)frag->bool) = x`
  (LABEL_TAC "xfix") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ine" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(INST [`n * n EXP b`,`n:num`]
     (SPEC_ALL CURVE_COVER_INERT_TORSION_FIXED)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dp" (MP_TAC o SPECL [w; x]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "wd" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "e2a") THEN
  (* the antisymmetry and the change of level *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n * n EXP b`; e2; u'; x]
    CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV) THEN
  ASM_REWRITE_TAC[RING_INV_1] THEN DISCH_THEN(LABEL_TAC "e2b") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `n EXP b`; e2;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`; x; u']
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEVEL) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_isotropy_weil_saved_interface;;
type_invention_error := mg_cover_isotropy_weil_saved_tie;;
