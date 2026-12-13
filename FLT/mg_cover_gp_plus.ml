(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS OVER AN ALGEBRAIC CLOSURE OF *)
(* Q: A CLASS KILLED BY p WHOSE FIELD IS LITTLE RAMIFIED AT p IS, UP TO A    *)
(* CLASS THAT THE INERTIA GROUP FIXES, A GOOD CLASS.                         *)
(*                                                                           *)
(* The setting is that of FLT/mg_cover_gp_end.ml: k an algebraic             *)
(* closure of Q, (v,mm) a place of k over a prime p <> 2, a covering with    *)
(* two components of a function field l over k at v whose residue curve has  *)
(* genus 0, with a coordinate datum; the decomposition group D of the place  *)
(* acts on l by coordinate automorphisms gal g over g, and the elements of   *)
(* the inertia group I keep the integers of the first chart and their        *)
(* residues.                                                                 *)
(*                                                                           *)
(* CURVE_COVER_GP_PLUS. Let x be a class of Pic0 l killed by p, and u i      *)
(* (i < n) units of v fixed by the elements of I that fix the p-th roots of  *)
(* 1, with p-th roots b i, such that every element of I that fixes the p-th  *)
(* roots of 1 and the b i fixes x. Then x - y is a good class for a class y  *)
(* that I fixes. (CURVE_COVER_GP_END of FLT/mg_cover_gp_end.ml with the      *)
(* theorem that the Kummer map of K0 is onto over every local layer,         *)
(* CURVE_COVER_K0_KUMMER_ONTO.)                                              *)
(*                                                                           *)
(* CURVE_COVER_GP_PLUS_CARRIER is the same theorem with the hypothesis       *)
(* gal (g o g') = gal g o gal g' asked on the elements of l only. (For maps  *)
(* gal g that are defined by a choice outside l, such as the maps of Laurent *)
(* series on their coefficients, the equation of functions is not at hand.)  *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of them (the comment at the    *)
(* lines). The text is priority-robust (num on top, then real, then int);    *)
(* the interface and type_invention_error are restored at the end.           *)
(* ========================================================================= *)

let mg_cover_gp_plus_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in a fresh load of that file. The   *)
(* second brings CURVE_COVER_K0_KUMMER_ONTO: the files that it still reads   *)
(* are read in the sequence and under the numeral priorities of a fresh      *)
(* load of that line.                                                        *)
type_invention_error := false;;
needs "FLT/mg_cover_gp_end.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_kummer_k0.ml";;
type_invention_error := true;;

let mg_cover_gp_plus_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE THEOREM.                                                           *)
(* ========================================================================= *)

(* CURVE_COVER_GP_PLUS and CURVE_COVER_GP_PLUS_CARRIER rest on the theorem   *)
(* CURVE_COVER_K0_KUMMER_ONTO of FLT/mg_cover_kummer_k0.ml. They are         *)
(* proved with a variant of prove without its test on the hypotheses of the  *)
(* result (they have none).                                                  *)

let mg_cover_gp_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_cover_gp_prove: justification gave wrong theorem";;

let CURVE_COVER_GP_PLUS = mg_cover_gp_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal n u b x.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g'. g IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mm) /\
             g' IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mm)
             ==> gal (g o g') = gal g o gal g') /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f) /\
     x IN group_carrier (curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x p = group_id (curve_pic0 (k,l) h) /\
     (!i. i < n
          ==> ring_unit (subring_generated k v) (u i) /\
              ring_pow k (b i) p = u i /\ b i IN ring_carrier k /\
              !g. g IN group_carrier (local_layer_inertia k v mm p)
                  ==> g (u i) = u i) /\
     (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm) /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> g z = z) /\
          (!i. i < n ==> g (b i) = b i)
          ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x = x)
     ==> ?y. y IN group_carrier (curve_pic0 (k,l) h) /\
             (!g. g IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) mm)
                  ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) y = y) /\
             curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (group_div (curve_pic0 (k,l) h) x y)`,
  let pth = TAUT
   `(q1 /\ q2 /\ q3 /\ q4 /\ q5 /\ q6 /\ q7 /\ r ==> w)
    ==> q1 /\ q2 /\ q3 /\ q4 /\ q5 /\ q6 /\ q7 ==> r ==> w` in
  let k1 = MATCH_MP pth (SPEC_ALL CURVE_COVER_K0_KUMMER_ONTO) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let kum =
      GENL [`f:num`; `io:((B->bool)frag->bool)->num->A`; `bt:num->A`]
       (MATCH_MP k1 (end_itlist CONJ (fst(chop_list 7 ths)))) in
    ACCEPT_TAC(MATCH_MP CURVE_COVER_GP_END
     (end_itlist CONJ (ths @ [kum])))));;

(* ========================================================================= *)
(* 2. THE FORM WITH THE COMPOSITION ON THE FUNCTION FIELD ONLY.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The map on the classes of Pic0 depends only on the values of the          *)
(* automorphism on the function field (the places are subsets of it).        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_IMAGE_EQ = prove
 (`!k l (h:A->B) (s:B->B) s' x.
        field l /\ (!z. z IN ring_carrier l ==> s' z = s z) /\
        x IN group_carrier (curve_pic0 (k,l) h)
        ==> IMAGE (frag_extend (frag_of o IMAGE s')) x =
            IMAGE (frag_extend (frag_of o IMAGE s)) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fl")
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") MP_TAC)) THEN
  USE_THEN "fl" (fun th -> REWRITE_TAC[MATCH_MP CURVE_PIC0 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dd") SUBST1_TAC)) THEN
  MATCH_MP_TAC(SET_RULE
   `(!e. e IN c ==> (f:P->Q) e = g e) ==> IMAGE f c = IMAGE g c`) THEN
  X_GEN_TAC `e:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "ec") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `e:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
  ANTS_TAC THENL
   [USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ec" ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(LABEL_TAC "sup") THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_THEN(fun th ->
    USE_THEN "sup" (fun sup ->
      LABEL_TAC "wl" (el 3 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP
        (MATCH_MP sup th)))))) THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!z. z IN c ==> (f:P->Q) z = g z) ==> IMAGE f c = IMAGE g c`) THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  USE_THEN "eq" MATCH_MP_TAC THEN
  USE_THEN "wl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A coordinate automorphism remains one when it is changed outside the      *)
(* function field into the identity.                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATE_AUTOMORPHISM_EQ = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg sg' tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     (!z. z IN ring_carrier l ==> sg' z = sg z) /\
     (!z. ~(z IN ring_carrier l) ==> sg' z = z)
     ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
           (sg',tg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_coordinate_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov")
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "as") (CONJUNCTS_THEN2 (LABEL_TAC "at")
       (CONJUNCTS_THEN2 (LABEL_TAC "sh") (LABEL_TAC "cl"))))
     (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "ne")))) THEN
  USE_THEN "at" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "hc" (CONJUNCT1(REWRITE_RULE
      [ring_homomorphism; SUBSET; FORALL_IN_IMAGE] (el 2 fs))) THEN
    LABEL_TAC "pl" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP
      (CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th)))))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `sg:B->B` THEN
    USE_THEN "as" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "eq" ACCEPT_TAC;
    X_GEN_TAC `c:A` THEN DISCH_THEN(fun th ->
      MG_GP_USE_TAC ["hc"; "eq"; "sh"] (function
        [hc; eq; sh] ->
          REWRITE_TAC[MATCH_MP eq (MATCH_MP hc th); MATCH_MP sh th]
      | _ -> NO_TAC));
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(fun jt ->
    USE_THEN "cl" (fun cl ->
      CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2") (MATCH_MP cl jt))) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `(ts:num->B) j IN ring_carrier l` THENL
     [POP_ASSUM(fun th ->
        USE_THEN "eq" (fun eq -> REWRITE_TAC[MATCH_MP eq th])) THEN
      USE_THEN "c1" ACCEPT_TAC;
      POP_ASSUM(fun th ->
        USE_THEN "ne" (fun ne -> ACCEPT_TAC(MATCH_MP ne th)))];
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_THEN(fun th ->
    MG_GP_USE_TAC ["pl"; "c2"] (function
      [pl; c2] ->
        LABEL_TAC "Pl" (el 3 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP
          (MATCH_MP pl (CONJUNCT1 th))))) THEN
        MP_TAC(MATCH_MP c2 th)
    | _ -> NO_TAC)) THEN
  SUBGOAL_THEN `IMAGE (sg':B->B) P = IMAGE sg P` SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!z. z IN c ==> (f:P->Q) z = g z) ==> IMAGE f c = IMAGE g c`) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    USE_THEN "eq" MATCH_MP_TAC THEN
    USE_THEN "Pl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with the composition of the automorphisms gal g asked on the  *)
(* function field only: gal (g o g') z = gal g (gal g' z) for z in l. (The   *)
(* theorem is applied to the maps that are gal g on l and the identity       *)
(* outside it; they are coordinate automorphisms with the same maps on the   *)
(* classes, and their composition law holds as an equation of functions.)    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_PLUS_CARRIER = mg_cover_gp_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal n u b x.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (!g g' z.
          g IN group_carrier
                (decomposition_group (subfield_generated k {},k) I mm) /\
          g' IN group_carrier
                 (decomposition_group (subfield_generated k {},k) I mm) /\
          z IN ring_carrier l
          ==> gal (g o g') z = gal g (gal g' z)) /\
     (!g f. g IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) mm) /\ f IN w1
            ==> gal g f IN w1 /\ r1 (gal g f) = r1 f) /\
     x IN group_carrier (curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x p = group_id (curve_pic0 (k,l) h) /\
     (!i. i < n
          ==> ring_unit (subring_generated k v) (u i) /\
              ring_pow k (b i) p = u i /\ b i IN ring_carrier k /\
              !g. g IN group_carrier (local_layer_inertia k v mm p)
                  ==> g (u i) = u i) /\
     (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm) /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> g z = z) /\
          (!i. i < n ==> g (b i) = b i)
          ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) x = x)
     ==> ?y. y IN group_carrier (curve_pic0 (k,l) h) /\
             (!g. g IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) mm)
                  ==> IMAGE (frag_extend (frag_of o IMAGE (gal g))) y = y) /\
             curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (group_div (curve_pic0 (k,l) h) x y)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb pp p2 vlo cov g0 dat aut gmul iw xJ xp un fix" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fl" (el 1 fs) THEN
    LABEL_TAC "w1c" (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
      (el 5 fs))))) THEN
  SUBGOAL_THEN
   `?gal1. !(g:A->A) (z:B).
        gal1 g z =
        if z IN ring_carrier l then (gal:(A->A)->B->B) g z else z`
  (X_CHOOSE_THEN `gal1:(A->A)->B->B` (LABEL_TAC "gd")) THENL
   [EXISTS_TAC `\(g:A->A) (z:B).
        if z IN ring_carrier l then (gal:(A->A)->B->B) g z else z` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(g:A->A) (z:B).
        z IN ring_carrier l ==> gal1 g z = (gal:(A->A)->B->B) g z) /\
    (!(g:A->A) (z:B).
        ~(z IN ring_carrier l) ==> (gal1:(A->A)->B->B) g z = z)`
  (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "ne")) THENL
   [USE_THEN "gd" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group (subfield_generated k {},k) I mm)
        ==> curve_cover_coordinate_automorphism (k,l) (h:A->B) (dom1,pm1)
              (t,ys:num->C->bool,ts) ((gal1:(A->A)->B->B) g,g)`
  (LABEL_TAC "aut1") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(fun gD ->
      MG_GP_USE_TAC ["cov"; "aut"; "eq"; "ne"] (function
        [cov; aut; eq; ne] ->
          let lem = INST
           [`(gal:(A->A)->B->B) g`,`sg:B->B`;
            `(gal1:(A->A)->B->B) g`,`sg':B->B`; `g:A->A`,`tg:A->A`]
           (SPEC_ALL CURVE_COVER_COORDINATE_AUTOMORPHISM_EQ) in
          ACCEPT_TAC(MATCH_MP lem (CONJ cov (CONJ (MATCH_MP aut gD)
            (CONJ (SPEC `g:A->A` eq) (SPEC `g:A->A` ne)))))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I mm) /\
           g' IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I mm)
           ==> (gal1:(A->A)->B->B) (g o g') = gal1 g o gal1 g'`
  (LABEL_TAC "gmul1") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gD") (LABEL_TAC "gD'")) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `z:B` THEN
    ASM_CASES_TAC `(z:B) IN ring_carrier l` THENL
     [POP_ASSUM(LABEL_TAC "zl") THEN
      MG_GP_USE_TAC ["zl"; "gD"; "gD'"; "eq"; "gmul"; "aut"] (function
        [zl; gD; gD'; eq; gmul; aut] ->
          let au = CONJUNCT1(REWRITE_RULE[curve_cover_coordinate_automorphism]
                    (MATCH_MP aut gD')) in
          let hm = MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
                    (REWRITE_RULE[ring_automorphism] au) in
          let zl' = MATCH_MP (CONJUNCT1(REWRITE_RULE
                     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE] hm)) zl in
          REWRITE_TAC[MATCH_MP eq zl; MATCH_MP eq zl';
                      MATCH_MP gmul (CONJ gD (CONJ gD' zl))]
      | _ -> NO_TAC);
      POP_ASSUM(fun th ->
        USE_THEN "ne" (fun ne -> REWRITE_TAC[MATCH_MP ne th]))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k v) mm) /\ f IN w1
          ==> (gal1:(A->A)->B->B) g f IN w1 /\
              (r1:B->C) (gal1 g f) = r1 f`
  (LABEL_TAC "iw1") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `f:B`] THEN DISCH_THEN(fun th ->
      MG_GP_USE_TAC ["w1c"; "eq"; "iw"] (function
        [w1c; eq; iw] ->
          REWRITE_TAC[MATCH_MP eq (MATCH_MP w1c (CONJUNCT2 th))] THEN
          ACCEPT_TAC(MATCH_MP iw th)
      | _ -> NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:A->A) c.
        c IN group_carrier (curve_pic0 (k,l) (h:A->B))
        ==> IMAGE (frag_extend (frag_of o IMAGE ((gal1:(A->A)->B->B) g))) c =
            IMAGE (frag_extend (frag_of o IMAGE ((gal:(A->A)->B->B) g))) c`
  (LABEL_TAC "cx") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `c:(B->bool)frag->bool`] THEN
    DISCH_THEN(fun cJ ->
      MG_GP_USE_TAC ["fl"; "eq"] (function
        [fl; eq] ->
          ACCEPT_TAC(MATCH_MP
           (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                    `(gal:(A->A)->B->B) g`; `(gal1:(A->A)->B->B) g`;
                    `c:(B->bool)frag->bool`] CURVE_PIC0_IMAGE_EQ)
           (CONJ fl (CONJ (SPEC `g:A->A` eq) cJ)))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) mm) /\
        (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> g z = z) /\
        (!i. i < n ==> g ((b:num->A) i) = b i)
        ==> IMAGE (frag_extend (frag_of o IMAGE ((gal1:(A->A)->B->B) g))) x =
            (x:(B->bool)frag->bool)`
  (LABEL_TAC "fix1") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(fun th ->
      MG_GP_USE_TAC ["cx"; "xJ"; "fix"] (function
        [cx; xJ; fix] ->
          REWRITE_TAC[MATCH_MP cx xJ] THEN ACCEPT_TAC(MATCH_MP fix th)
      | _ -> NO_TAC));
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "aut1"; "gmul1"; "iw1";
    "xJ"; "xp"; "un"; "fix1"]
   (fun l ->
      X_CHOOSE_THEN `y:(B->bool)frag->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "yJ")
         (CONJUNCTS_THEN2 (LABEL_TAC "yfix") (LABEL_TAC "good")))
       (MATCH_MP CURVE_COVER_GP_PLUS (end_itlist CONJ l))) THEN
  EXISTS_TAC `y:(B->bool)frag->bool` THEN
  MG_GP_USE_TAC ["yJ"; "yfix"; "good"; "cx"] (function
    [yJ; yfix; good; cx] ->
      ACCEPT_TAC(CONJ yJ (CONJ (REWRITE_RULE[MATCH_MP cx yJ] yfix) good))
  | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_gp_plus_saved_interface;;
type_invention_error := mg_cover_gp_plus_saved_tie;;
