(* ========================================================================= *)
(* A COVERING WITH TWO COMPONENTS AT RESIDUE GENUS 0 OVER AN ALGEBRAIC       *)
(* CLOSURE OF Q: THE FINITE PART OF THE p-TORSION IS ISOTROPIC.              *)
(*                                                                           *)
(* Setting (FLT/mg_cover_gp_end.ml): k an algebraic closure of Q             *)
(* (qbar_setting), (v,mm) a place of k over an odd prime p, a covering with  *)
(* two components of a curve over k whose residue curve has genus 0, with a  *)
(* coordinate datum (t,ys,ts). The finite part of level p is the set of the  *)
(* good classes killed by p (curve_cover_fin, FLT/mg_cover_parts.ml),        *)
(* the toric part its radical for a divisorial Weil pairing of level p       *)
(* (curve_cover_toric).                                                      *)
(*                                                                           *)
(* The theorems:                                                             *)
(*  CURVE_COVER_GP_TORSION_SCALAR                                            *)
(*     an element g of the inertia group that raises the p-th roots of unity *)
(*     to the power c and acts on the function field by a coordinate         *)
(*     automorphism (sg,g) maps every u in K0 with p-th power 1 to u^c       *)
(*     (CURVE_COVER_K0_TORSION_SCALAR_ROOT of FLT/                           *)
(*     mg_cover_k0_inertia.ml at lam = z - 1, z of order p; g is the         *)
(*     identity modulo mm);                                                  *)
(*  CURVE_COVER_FIN_PRIME_K0                                                 *)
(*     a good class killed by p lies in K0 (the residue curve has genus 0    *)
(*     and characteristic p: CURVE_COVER_K0_ROOT_GOOD);                      *)
(*  CURVE_DIVISORIAL_WEIL_PAIRING_SQUARE_ISOTROPIC                           *)
(*     for a divisorial Weil pairing e of an odd level n and a semilinear    *)
(*     pair (sg,tg) with tg the square on the n-th roots of unity: two       *)
(*     classes u, x killed by n with sg u = u^2 and sg x = x^2 have          *)
(*     e u x = 1 (e(u,x)^4 = e(sg u,sg x) = tg (e(u,x)) = e(u,x)^2);         *)
(*  CURVE_COVER_GP_FIN_SUBSET_TORIC                                          *)
(*     if the elements of the inertia group act by coordinate automorphisms  *)
(*     (gal g,g) and a pairing of level p exists, the finite part of level p *)
(*     lies in the toric part: the inertia group has an element that squares *)
(*     the p-th roots of unity (FLT/cycloinertia.ml).                        *)
(*                                                                           *)
(* The text is priority-robust (num on top, then real, then int); the        *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)

let mg_cover_gp_toric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_gp_end.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0_inertia.ml";;
type_invention_error := true;;

let mg_cover_gp_toric_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE INERTIA GROUP ON THE p-TORSION OF K0.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element g of the inertia group with g z = z^c on the p-th roots of     *)
(* unity, acting on the function field by a pair (sg,g) of the datum, maps   *)
(* every class u of K0 killed by p to u^c.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_TORSION_SCALAR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm sg g c u.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     g IN group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) mm) /\
     (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
          ==> g z = ring_pow k z c) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,g) /\
     u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u =
         group_pow (curve_pic0 (k,l) h) u c`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pp p2 vlo cov g0 dat gI gc ag uk up" THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    let c3 = CONJ a (CONJ b c) in
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS c3)
    and sts = CONJUNCTS(MATCH_MP LOCAL_PLACE_SETTING c3) in
    USE_THEN "gI" (fun gi ->
      LABEL_TAC "gres" (CONJUNCT2(MATCH_MP (el 1 ths) gi))) THEN
    LABEL_TAC "vs" (el 3 sts) THEN LABEL_TAC "mx" (el 4 sts) THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT c3)))) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "zk"; "zo"] (fun l ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS
                (end_itlist CONJ l)) in
    MAP_EVERY (fun (lab,i) -> LABEL_TAC lab (el i ths))
     ["pp0",0; "pp1",1; "lamp",3; "base",4]) THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "av" (el 5 bs) THEN LABEL_TAC "ub" (el 6 bs) THEN
    LABEL_TAC "fk" (el 0 fs) THEN LABEL_TAC "vk" (el 13 fs)) THEN
  SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` (LABEL_TAC "zp") THENL
   [USE_THEN "zo" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_POW_RING_ORDER THEN USE_THEN "zk" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) z = ring_pow k z c` (LABEL_TAC "tz") THENL
   [USE_THEN "gc" MATCH_MP_TAC THEN
    USE_THEN "zk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "zp" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN v ==> (abv:A->real) (ring_sub k (g x) x) < &1`
  (LABEL_TAC "ti") THENL
   [X_GEN_TAC `x:A` THEN DISCH_THEN(LABEL_TAC "xv") THEN
    MG_GP_USE_TAC ["xv"; "gres"; "vs"; "mx"; "fk"; "av"; "ub"; "vk"]
     (function
        [xv; gres; vs; mx; fk; av; ub; vk] ->
          let meq = EQ_MP (ISPEC `mm:A->bool`
                      (MATCH_MP VALUATION_SUBRING_MAXIMAL_IDEAL vs)) mx in
          let yv = REWRITE_RULE[IN_ELIM_THM]
                    (SUBS[meq] (MATCH_MP gres xv)) in
          let yk = MATCH_MP vk (CONJUNCT1 yv) in
          MP_TAC yv THEN
          REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_UNIT_BALL_NONUNIT
            (CONJ fk (CONJ av (CONJ ub yk)))]
      | _ -> NO_TAC);
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["cov"; "g0"; "dat"; "pp"; "p2"; "pp0"; "pp1"; "zk"; "lamp"; "base";
    "ag"; "ti"; "tz"; "uk"; "up"]
   (fun l -> ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_TORSION_SCALAR_ROOT
               (end_itlist CONJ l))));;

(* ========================================================================= *)
(* 2. THE GOOD CLASSES KILLED BY p LIE IN K0.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over a residue curve of genus 0 and characteristic p: a good class x      *)
(* with p-th power 1 is the class of an admissible divisor d; the class of   *)
(* p d is the identity, which lies in K0, so the class of d lies in K0       *)
(* (CURVE_COVER_K0_ROOT_GOOD).                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIN_PRIME_K0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     prime p /\ ring_char fb = p /\
     x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) p
     ==> x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 pp pc xf" THEN
  USE_THEN "xf" (MP_TAC o
    REWRITE_RULE[IN_CURVE_COVER_FIN; curve_cover_good_class]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xJ") (CONJUNCTS_THEN2
   (LABEL_TAC "xp") (X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "adm") (LABEL_TAC "xd"))))) THEN
  MG_GP_USE_TAC ["cov"; "g0"; "pp"; "pc"; "adm"; "xd"; "xp"] (function
      [cov; g0; pp; pc; adm; xd; xp] ->
        let fl = el 1 (CONJUNCTS
                  (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)) in
        let dg = MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS cov)
                  (CONJUNCT1(GEN_REWRITE_RULE I [curve_cover_admissible]
                    adm)) in
        let dd = MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov adm) in
        let pw = SPEC `p:num`
                  (MATCH_MP CURVE_PIC0_COSET_POW (CONJ fl (CONJ dg dd))) in
        let idk = MATCH_MP IN_SUBGROUP_ID
                   (MATCH_MP CURVE_COVER_K0_SUBGROUP cov) in
        let eq = TRANS (SYM pw) (SUBS[xd] xp) in
        let pk = SUBS[SYM eq] idk in
        SUBST1_TAC xd THEN
        ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_ROOT_GOOD
          (CONJ cov (CONJ g0 (CONJ pp (CONJ pc (CONJ adm pk))))))
    | _ -> NO_TAC));;

(* ========================================================================= *)
(* 3. THE PAIRING STEP.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let e be a divisorial Weil pairing of an odd level n and (sg,tg) a        *)
(* semilinear pair such that tg squares the n-th roots of unity. If u and x  *)
(* are killed by n and sg maps each of them to its square, then e u x = 1:   *)
(* w = e u x is an n-th root of unity with w^4 = e (sg u) (sg x) = tg w =    *)
(* w^2, so w^2 = 1, and n is odd.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_SQUARE_ISOTROPIC = prove
 (`!k l (h:A->B) n e sg tg u x.
        field_extension (k,l) h /\ coprime(2,n) /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> tg z = ring_pow k z 2) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        IMAGE (frag_extend (frag_of o IMAGE sg)) u =
        group_pow (curve_pic0 (k,l) h) u 2 /\
        IMAGE (frag_extend (frag_of o IMAGE sg)) x =
        group_pow (curve_pic0 (k,l) h) x 2
        ==> e u x = ring_1 k`,
  let idem = prove
   (`!r (a:A). field r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
               ring_mul r a a = a ==> a = ring_1 r`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe cop n0 pd pair sa ta comp tz uJ un xJ xn su sx" THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "fk"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th)))) THEN
  MG_GP_USE_TAC ["fe"; "pair"; "uJ"; "un"; "xJ"; "xn"] (fun l ->
    let hyp = end_itlist CONJ l in
    CONJUNCTS_THEN2 (LABEL_TAC "wk") (LABEL_TAC "w0")
     (MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO hyp) THEN
    LABEL_TAC "pl" (MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT hyp) THEN
    LABEL_TAC "pr" (MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT hyp))
  THEN
  SUBGOAL_THEN
   `ring_pow k
     ((e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u x) n =
    ring_1 k`
  (LABEL_TAC "wn") THENL
   [USE_THEN "pl" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x 2 IN
    group_carrier (curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) (group_pow (curve_pic0 (k,l) h) x 2) n =
    group_id (curve_pic0 (k,l) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "x2J") (LABEL_TAC "x2n")) THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["fe"; "n0"; "pd"; "pair"; "sa"; "ta"; "comp"; "uJ"; "un"; "xJ"; "xn"]
   (fun l -> MP_TAC(MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR
               (end_itlist CONJ l))) THEN
  USE_THEN "su" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sx" (fun th -> REWRITE_TAC[th]) THEN
  MG_GP_USE_TAC ["fe"; "pair"; "uJ"; "un"; "x2J"; "x2n"] (fun l ->
    REWRITE_TAC[MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT
                 (end_itlist CONJ l)]) THEN
  USE_THEN "pr" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(tg:A->A) ((e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u x) =
    ring_pow k (e u x) 2`
  SUBST1_TAC THENL
   [USE_THEN "tz" MATCH_MP_TAC THEN
    USE_THEN "wk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wn" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sq") THEN
  SUBGOAL_THEN
   `ring_pow k
     ((e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u x) 2 =
    ring_1 k`
  (LABEL_TAC "w2") THENL
   [MATCH_MP_TAC idem THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[th;
      MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN th]) THEN
    USE_THEN "wk" (fun wk -> USE_THEN "fk" (fun fk ->
      REWRITE_TAC[MATCH_MP RING_POW wk;
        MATCH_MP INTEGRAL_DOMAIN_POW_EQ_0
          (CONJ (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN fk) wk);
        GSYM(MATCH_MP RING_POW_2 (SPEC `2` (MATCH_MP RING_POW wk)));
        ARITH_EQ])) THEN
    USE_THEN "w0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sq" ACCEPT_TAC;
    ALL_TAC] THEN
  MG_GP_USE_TAC ["wk"; "cop"; "w2"; "wn"] (function
      [wk; cop; w2; wn] ->
        ACCEPT_TAC(EQ_MP (MATCH_MP RING_POW_COPRIME_EQ_1 (CONJ wk cop))
                         (CONJ w2 wn))
    | _ -> NO_TAC));;

(* ========================================================================= *)
(* 4. THE FINITE PART OF LEVEL p LIES IN THE TORIC PART.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the elements g of the inertia group act on the function field by       *)
(* coordinate automorphisms (gal g,g) and e is a pairing of level p, then    *)
(* e u x = 1 for all good classes u, x killed by p: they lie in K0, the      *)
(* inertia group has an element g that squares the p-th roots of unity, and  *)
(* gal g squares u and x.                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GP_FIN_SUBSET_TORIC = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p mm gal.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     valuation_lies_over k (v,mm) p /\
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!g. g IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm)
          ==> curve_cover_coordinate_automorphism (k,l) h (dom1,pm1)
                (t,ys,ts) (gal g,g)) /\
     (?e. curve_divisorial_weil_pairing (k,l) h p e)
     ==> curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) p SUBSET
         curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) p`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb pp p2 vlo cov g0 dat aut (@e. pair)" THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    let c3 = CONJ a (CONJ b c) in
    LABEL_TAC "st" (MATCH_MP LOCAL_PLACE_SETTING c3) THEN
    X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo"))
     (MATCH_MP LOCAL_PLACE_PRIME_ROOT c3)))) THEN
  MG_GP_USE_TAC ["qb"; "pp"; "vlo"; "cov"; "zk"; "zo"] (fun l ->
    LABEL_TAC "pc" (el 5 (CONJUNCTS
      (MATCH_MP CURVE_COVER_QBAR_PRIME_FACTS (end_itlist CONJ l))))) THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fe" (el 0 bs) THEN LABEL_TAC "pd" (el 3 fs)) THEN
  USE_THEN "pp" (fun pp -> USE_THEN "p2" (fun p2 ->
    LABEL_TAC "cop" (MATCH_MP DISTINCT_PRIME_COPRIME
      (CONJ PRIME_2 (CONJ pp (GSYM p2)))) THEN
    LABEL_TAC "pn0" (MATCH_MP PRIME_IMP_NZ pp))) THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [USE_THEN "pp" (MP_TAC o MATCH_MP PRIME_GE_2) THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `1`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  REWRITE_TAC[EXP_1; NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [USE_THEN "st" (fun st ->
      let ss = CONJUNCTS st in REWRITE_TAC[el 0 ss; el 1 ss; el 6 ss]) THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "vlo" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE; INT_OF_NUM_LT;
                INT_OF_NUM_EQ; GSYM num_coprime] THEN
    ASM_REWRITE_TAC[ARITH] THEN
    UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` (CONJUNCTS_THEN2 (LABEL_TAC "gI")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gz")))) THEN
  USE_THEN "gI" (fun gi -> USE_THEN "aut" (fun aut ->
    LABEL_TAC "ag" (MATCH_MP aut gi))) THEN
  REWRITE_TAC[SUBSET; IN_CURVE_COVER_TORIC] THEN
  X_GEN_TAC `u:(B->bool)frag->bool` THEN DISCH_THEN(LABEL_TAC "uf") THEN
  USE_THEN "uf" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pn0" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A` THEN
  USE_THEN "pair" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_THEN(LABEL_TAC "xf") THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "gI"; "gz"; "ag"; "pc";
    "uf"; "xf"; "fe"; "pd"; "pair"; "cop"; "pn0"]
   (function
      [qb; pp; p2; vlo; cov; g0; dat; gI; gz; ag; pc; uf; xf; fe; pd; pair;
       cop; pn0] ->
        let fin th = CONJUNCTS(REWRITE_RULE[IN_CURVE_COVER_FIN] th) in
        let uJ = el 0 (fin uf) and un = el 1 (fin uf)
        and xJ = el 0 (fin xf) and xn = el 1 (fin xf) in
        let k0 th = MATCH_MP CURVE_COVER_FIN_PRIME_K0
                     (CONJ cov (CONJ g0 (CONJ pp (CONJ pc th)))) in
        let sc th tn = MATCH_MP CURVE_COVER_GP_TORSION_SCALAR
                        (CONJ qb (CONJ pp (CONJ p2 (CONJ vlo (CONJ cov
                          (CONJ g0 (CONJ dat (CONJ gI (CONJ gz (CONJ ag
                            (CONJ (k0 th) tn))))))))))) in
        let auts = CONJUNCTS(GEN_REWRITE_RULE I
                    [curve_cover_coordinate_automorphism] ag) in
        ACCEPT_TAC(MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_SQUARE_ISOTROPIC
          (CONJ fe (CONJ cop (CONJ pn0 (CONJ pd (CONJ pair
            (CONJ (el 0 auts) (CONJ (el 1 auts) (CONJ (el 2 auts)
              (CONJ gz (CONJ uJ (CONJ un (CONJ xJ (CONJ xn
                (CONJ (sc uf un) (sc xf xn))))))))))))))))
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_gp_toric_saved_interface;;
type_invention_error := mg_cover_gp_toric_saved_tie;;
