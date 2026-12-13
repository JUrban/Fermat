(* ========================================================================= *)
(* Torsion line bundles on a two-chart model: products of bundles, and the   *)
(* trivialization modulo p of a bundle by sections with given residues.      *)
(*                                                                           *)
(* The setting is the datum of FLT/mg_lift_bundle1.ml: a field f over a      *)
(* ring r through h, p = h pu, two charts a1, a2 with overlap a12; an        *)
(* invertible module over a chart a is a pair (m,m') of a-submodules of f    *)
(* with m m' inside a and 1 in the span of the products. Beside it: a        *)
(* subring w0 of f that holds the chart and the modules, and a ring          *)
(* homomorphism rs of w0 into a ring kb (on the model of a curve: a          *)
(* valuation ring of a component of the special fibre with its residue       *)
(* map).                                                                     *)
(*                                                                           *)
(* Section 1: the rules of a homomorphism on a subring; the span of the      *)
(* products of a submodule with a set is a submodule; the transfer of        *)
(* products along the powers of an element.                                  *)
(* Section 2: CHART_INVERTIBLE_UNIT, LIFT_BUNDLE_UNIT (the unit bundle),     *)
(* CHART_INVERTIBLE_SWAP, LIFT_BUNDLE_SWAP (the inverse bundle),             *)
(* CHART_INVERTIBLE_MUL, LIFT_BUNDLE_MUL (the product of two invertible      *)
(* modules, of two bundles: the spans of the products), and                  *)
(* CHART_INVERTIBLE_MULTIPLE: if t y is a multiple of p in a larger ring ab  *)
(* for every y of the inverse, then t is p times an element of every         *)
(* ab-module that holds the module.                                          *)
(* Section 3: S3E_RESIDUE_SECTION: a module element with a given residue ps, *)
(* as soon as ps rs(y) is a residue of the chart for every y of the          *)
(* inverse. S3E_CERTIFICATE: let ee in the chart a have residue <> 0 and     *)
(* carry the kernel of rs on a into p a (rs p = 0, kb a domain); for um in   *)
(* m and um' in m', both in a, with um um' = 1 modulo (p, ee) a, and any vn  *)
(* in m, vn' in m': if the residues of um + ee vn and um' + ee vn' are       *)
(* inverse to each other, their product is 1 modulo p a. The hypothesis on   *)
(* ee cannot be dropped: S3E_CERTIFICATE_CONVERSE (for the unit module the   *)
(* conclusion for all vn, vn' gives it back). S3E_OVERLAP: two such          *)
(* sections on the two charts of a bundle with the same residue differ by p  *)
(* times a section over the overlap (the third clause of lift_triv).         *)
(*                                                                           *)
(* The file needs FLT/mg_g6_dict_unit.ml.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

let mg_g6_s3_alg_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_unit.ml";;
type_invention_error := mg_g6_s3_alg_saved_tie;;

let mg_g6_s3_alg_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rules of a ring homomorphism rs that is given on a subring w0 of f    *)
(* (as a homomorphism of subring_generated f w0), in the operations of f.    *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_RULES = prove
 (`!(f:B ring) w0 (kb:D ring) rs.
        w0 subring_of f /\ ring_homomorphism (subring_generated f w0,kb) rs
        ==> (!x. x IN w0 ==> rs x IN ring_carrier kb) /\
            rs (ring_0 f) = ring_0 kb /\ rs (ring_1 f) = ring_1 kb /\
            (!x. x IN w0 ==> rs (ring_neg f x) = ring_neg kb (rs x)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_add f x y) = ring_add kb (rs x) (rs y)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_sub f x y) = ring_sub kb (rs x) (rs y)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_mul f x y) = ring_mul kb (rs x) (rs y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  DISCH_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three proof tools for a residue map rs : w0 -> kb (the names f, w0, kb,   *)
(* rs are those of the statements below). LFT_RS_RULES_TAC puts the rules of *)
(* rs among the assumptions; LFT_RS_TAC carries rs through the sums,         *)
(* differences, negatives and products of the goal by these rules, proving   *)
(* the memberships in w0 by LFT_MEM_TAC, and rewrites rs 0 and rs 1;         *)
(* LFT_LABEL_EQ_TAC labels the assumption that is an equation with a given   *)
(* left-hand side.                                                           *)
(* ------------------------------------------------------------------------- *)

let LFT_RS_RULES_TAC : tactic =
  STRIP_ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUBRING_RULES
    (CONJ (ASSUME `(w0:B->bool) subring_of f`)
          (ASSUME `ring_homomorphism (subring_generated f w0,kb)
                                     (rs:B->D)`)));;

let LFT_RS_TAC : tactic =
  let is_rs tm =
    is_comb tm && is_var(rator tm) && fst(dest_var(rator tm)) = "rs" in
  fun (asl,w as gl) ->
    let ths = map snd asl in
    let crules = filter (fun th ->
      let bod = snd(strip_forall(concl th)) in
      is_imp bod && is_eq(rand bod) && is_rs(lhs(rand bod))) ths
    and urules = filter (fun th ->
      let c = concl th in
      is_eq c && is_rs(lhs c) &&
      (let x = rand(lhs c) in
       is_comb x && is_const(rator x) &&
       mem (fst(dest_const(rator x))) ["ring_0"; "ring_1"])) ths in
    let inst tm = tryfind (fun th -> PART_MATCH (lhs o rand) th tm) crules in
    let rec step (_,w' as gl') =
      let tms = try [find_term (can inst) w'] with Failure _ -> [] in
      if tms = [] then REWRITE_TAC urules gl' else
      let ith = inst (hd tms) in
      (SUBGOAL_THEN (lhand(concl ith)) MP_TAC THENL
        [REPEAT CONJ_TAC THEN LFT_MEM_TAC;
         DISCH_THEN(fun sth -> CHANGED_TAC(REWRITE_TAC[MP ith sth])) THEN
         step]) gl' in
    step gl;;

let LFT_LABEL_EQ_TAC (s:string) (l:term) : tactic =
  FIRST_X_ASSUM(LABEL_TAC s o check (fun th ->
    is_eq(concl th) && aconv (lhs(concl th)) l));;

(* ------------------------------------------------------------------------- *)
(* The span of the products of a submodule m over a with a set t is a        *)
(* submodule over a.                                                         *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_SETMUL_SUBMODULE = prove
 (`!r f (h:A->B) a m t.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        ring_submodule f a m /\ t SUBSET ring_carrier f
        ==> ring_submodule f a (ring_span (r,f) h (ring_setmul f m t))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [ring_submodule] THEN
  REWRITE_TAC[RING_SPAN_SUBSET; RING_SPAN_0; RING_SPAN_ADD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  MAP_EVERY X_GEN_TAC [`c:B`; `e:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (m:B->bool) t`;
    `{x:B | x IN ring_carrier f /\
            ring_mul f c x IN
            ring_span (r,f) (h:A->B) (ring_setmul f m t)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_add f (ring_mul f c x1) (ring_mul f c x2):B`];
      MAP_EVERY X_GEN_TAC [`d:A`; `x1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f ((h:A->B) d) (ring_mul f c x1)`];
      X_GEN_TAC `x1:B` THEN
      REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`ring_mul f c y:B`; `z:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_RING_WITH []];
        LFT_MEM_TAC]];
    DISCH_THEN(MP_TAC o SPEC `e:B`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transfer of products along the powers of an element c: if every x of m    *)
(* (of t) has some c^k x in m' (in t'), then every element of the span of    *)
(* the products m t has some c^k x in the span of the products m' t'.        *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_SETMUL_POWER_TRANSFER = prove
 (`!r f (h:A->B) a c m t m' t'.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!d. d IN ring_carrier r ==> h d IN a) /\ c IN a /\
        m SUBSET ring_carrier f /\ t SUBSET ring_carrier f /\
        ring_submodule f a m' /\ t' SUBSET ring_carrier f /\
        (!x. x IN m ==> ?k. ring_mul f (ring_pow f c k) x IN m') /\
        (!x. x IN t ==> ?k. ring_mul f (ring_pow f c k) x IN t')
        ==> !x. x IN ring_span (r,f) h (ring_setmul f m t)
                ==> ?k. ring_mul f (ring_pow f c k) x IN
                        ring_span (r,f) h (ring_setmul f m' t')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_SPAN_POWER_TRANSFER THEN EXISTS_TAC `a:B->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_SETMUL_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  X_GEN_TAC `x:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `?k1. ring_mul f (ring_pow f c k1) y IN (m':B->bool)`
  (X_CHOOSE_TAC `k1:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?k2. ring_mul f (ring_pow f c k2) z IN (t':B->bool)`
  (X_CHOOSE_TAC `k2:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B) IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  EXISTS_TAC `k1 + k2:num` THEN
  MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f (ring_pow f c k1) y:B`;
      `ring_mul f (ring_pow f c k2) z:B`] THEN
    ASM_REWRITE_TAC[] THEN
    LFT_RING_WITH [LFT_POW_ADD_THM `c:B` `k1:num` `k2:num`];
    LFT_MEM_TAC]);;

(* ========================================================================= *)
(* Section 2. The unit bundle, products of invertible modules and of         *)
(* bundles, multiples of p in an invertible module.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chart itself is an invertible module (its own inverse), and the       *)
(* charts of a datum are a bundle.                                           *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_UNIT = prove
 (`!r f (h:A->B) a.
        ring_homomorphism (r,f) h /\ a subring_of f
        ==> chart_invertible (r,f) h a (a,a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  REWRITE_TAC[chart_invertible; ring_submodule] THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[RING_1] THEN
  REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_1 f:B`] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1]);;

let LIFT_BUNDLE_UNIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12)
        ==> lift_bundle (r,f) h (j,w) (a1,a2) (a1,a1,a2,a2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LFT_SETUP_TAC THEN
  REWRITE_TAC[lift_bundle] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CHART_INVERTIBLE_UNIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CHART_INVERTIBLE_UNIT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of an invertible module is invertible (with the module as     *)
(* its inverse), and the inverse bundle is a bundle: the gluing of the       *)
(* inverses is LIFT_BUNDLE_DUAL_GLUE.                                        *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_SWAP = prove
 (`!r f (h:A->B) a m m'.
        a subring_of f /\ chart_invertible (r,f) h a (m,m')
        ==> chart_invertible (r,f) h a (m',m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN
  REWRITE_TAC[chart_invertible] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    LFT_MEM_AS `ring_mul f y x:B`;
    SUBGOAL_THEN `ring_setmul f (m':B->bool) m = ring_setmul f m m'`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_SETMUL_SYM THEN ASM_REWRITE_TAC[SUBSET]]);;

let LIFT_BUNDLE_SWAP = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> lift_bundle (r,f) h (j,w) (a1,a2) (n1',n1,n2',n2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_BUNDLE_DUAL_GLUE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  REWRITE_TAC[lift_bundle] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC CHART_INVERTIBLE_SWAP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product of two invertible modules over a chart (the span of the       *)
(* products), with the product of the inverses, is invertible: the products  *)
(* of products lie in the chart, and 1 = 1 1 is a combination of products    *)
(* of products.                                                              *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_MUL = prove
 (`!r f (h:A->B) a m m' n n'.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (m,m') /\
        chart_invertible (r,f) h a (n,n')
        ==> chart_invertible (r,f) h a
             (ring_span (r,f) h (ring_setmul f m n),
              ring_span (r,f) h (ring_setmul f m' n'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [chart_invertible])) THEN
  LFT_SUBMODULE_TAC THEN
  REWRITE_TAC[chart_invertible] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_SETMUL_SUBMODULE THEN ASM_REWRITE_TAC[SUBSET];
    MATCH_MP_TAC RING_SPAN_SETMUL_SUBMODULE THEN ASM_REWRITE_TAC[SUBSET];
    MATCH_MP_TAC RING_SPAN_BILINEAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `y2:B`
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
         (K ALL_TAC)))) THEN
      LFT_MEM_AS `ring_mul f (ring_mul f x1 y1) (ring_mul f x2 y2):B`];
    SUBGOAL_THEN `ring_1 f:B = ring_mul f (ring_1 f) (ring_1 f)`
    SUBST1_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `ring_setmul f (m:B->bool) m'`;
      `ring_setmul f (n:B->bool) n'`;
      `ring_span (r,f) (h:A->B)
        (ring_setmul f (ring_span (r,f) h (ring_setmul f m n))
                       (ring_span (r,f) h (ring_setmul f m' n')))`]
      RING_SPAN_BILINEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SPAN_0; RING_SPAN_ADD] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUBSET; RING_SPAN_SUBSET];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
        GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_setmul] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x1':B`
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
         (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `x2':B`
             (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
           (K ALL_TAC)))) THEN
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC
           [`ring_mul f x1 x2:B`; `ring_mul f x1' x2':B`] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
             [REWRITE_TAC[IN_ELIM_THM] THEN
              MAP_EVERY EXISTS_TAC [`x1:B`; `x2:B`] THEN
              ASM_REWRITE_TAC[];
              LFT_MEM_TAC];
            MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
             [REWRITE_TAC[IN_ELIM_THM] THEN
              MAP_EVERY EXISTS_TAC [`x1':B`; `x2':B`] THEN
              ASM_REWRITE_TAC[];
              LFT_MEM_TAC];
            LFT_RING_WITH []];
          LFT_MEM_TAC]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The product of two bundles is a bundle: both charts by                    *)
(* CHART_INVERTIBLE_MUL, and the spans on the overlap agree because a power  *)
(* of w (of j) carries products into products.                               *)
(* ------------------------------------------------------------------------- *)

let LIFT_BUNDLE_MUL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j w a1 a2 a12
    n1 n1' n2 n2' k1 k1' k2 k2'.
     lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
     lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
     lift_bundle (r,f) h (j,w) (a1,a2) (k1,k1',k2,k2')
     ==> lift_bundle (r,f) h (j,w) (a1,a2)
          (ring_span (r,f) h (ring_setmul f n1 k1),
           ring_span (r,f) h (ring_setmul f n1' k1'),
           ring_span (r,f) h (ring_setmul f n2 k2),
           ring_span (r,f) h (ring_setmul f n2' k2'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lift_bundle])) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [chart_invertible] th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `(n1:B->bool) SUBSET ring_carrier f /\
    (n2:B->bool) SUBSET ring_carrier f /\
    (k1:B->bool) SUBSET ring_carrier f /\
    (k2:B->bool) SUBSET ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_submodule (f:B ring) a1 n1` THEN
    UNDISCH_TAC `ring_submodule (f:B ring) a2 n2` THEN
    UNDISCH_TAC `ring_submodule (f:B ring) a1 k1` THEN
    UNDISCH_TAC `ring_submodule (f:B ring) a2 k2` THEN
    SIMP_TAC[ring_submodule];
    ALL_TAC] THEN
  REWRITE_TAC[lift_bundle] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CHART_INVERTIBLE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CHART_INVERTIBLE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_SETMUL_POWER_TRANSFER THEN
    EXISTS_TAC `a2:B->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_SETMUL_POWER_TRANSFER THEN
    EXISTS_TAC `a1:B->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of p in an invertible module, tested on the inverse: let (n,n') *)
(* be invertible over the chart a, ab a ring that holds a, mm a module over  *)
(* ab that holds n. If t y is p times an element of ab for every y of n',    *)
(* then t is p times an element of mm (1 is a combination of products x y,   *)
(* and t x y = p s x).                                                       *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_MULTIPLE = prove
 (`!r f (h:A->B) a ab n n' mm p t.
        ring_homomorphism (r,f) h /\ a subring_of f /\ ab subring_of f /\
        (!x. x IN a ==> x IN ab) /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (n,n') /\
        ring_submodule f ab mm /\ (!x. x IN n ==> x IN mm) /\
        p IN ring_carrier f /\ t IN ring_carrier f /\
        (!y. y IN n' ==> ?s. s IN ab /\ ring_mul f t y = ring_mul f p s)
        ==> ?z. z IN mm /\ t = ring_mul f p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (n:B->bool) n'`;
    `{x:B | x IN ring_carrier f /\
            ?z. z IN mm /\ ring_mul f t x = ring_mul f p z}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC `ring_0 f:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2"))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_add f z1 z2:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["e1"; "e2"] []];
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f ((h:A->B) c) z1` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["e1"] []];
      X_GEN_TAC `x1:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `?s. s IN ab /\ ring_mul f t y = ring_mul f p (s:B)`
      (X_CHOOSE_THEN `s:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f s x:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["e1"] []]];
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")) o CONJUNCT2) THEN
    EXISTS_TAC `z:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_RING_LABELS ["e1"] []]]);;

(* ========================================================================= *)
(* Section 3. Sections with given residues: the residue section, the         *)
(* certificate, the overlap.                                                 *)
(* ========================================================================= *)

(* The setting of the statements on one chart: the rules of h, of rs, of     *)
(* the subrings a and w0 and of the invertible module among the              *)
(* assumptions, the inclusions as rules.                                     *)
let LFT_RS_CHART_TAC : tactic =
  STRIP_ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RULES
    (ASSUME `ring_homomorphism (r,f) (h:A->B)`)) THEN
  LFT_RS_RULES_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The residue section. (nm,nm') invertible over a, all inside w0. If        *)
(* ps rs(y) is the residue of an element of a for every y of nm', then ps    *)
(* is the residue of an element of nm: 1 = sum c_k x_k y_k with x_k in nm,   *)
(* y_k in nm', and vn = sum c_k al_k x_k with rs(al_k) = ps rs(y_k).         *)
(* ------------------------------------------------------------------------- *)

let S3E_RESIDUE_SECTION = prove
 (`!(r:A ring) (f:B ring) (h:A->B) a nm nm' w0 (kb:D ring) (rs:B->D) ps.
     field f /\ ring_homomorphism (r,f) h /\ a subring_of f /\
     (!c. c IN ring_carrier r ==> h c IN a) /\
     chart_invertible (r,f) h a (nm,nm') /\
     w0 subring_of f /\ a SUBSET w0 /\ nm SUBSET w0 /\ nm' SUBSET w0 /\
     ring_homomorphism (subring_generated f w0,kb) rs /\
     ps IN ring_carrier kb /\
     (!y. y IN nm' ==> ?al. al IN a /\ rs al = ring_mul kb ps (rs y))
     ==> ?vn. vn IN nm /\ rs vn = ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LFT_RS_CHART_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (nm:B->bool) nm'`;
    `{z:B | z IN w0 /\
            ?v. v IN nm /\ (rs:B->D) v = ring_mul kb ps (rs z)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC `ring_0 f:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RS_TAC THEN LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2"))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_add f v1 v2:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      LFT_RS_TAC THEN LFT_RING_LABELS ["e1"; "e2"] [];
      MAP_EVERY X_GEN_TAC [`c:A`; `z1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f ((h:A->B) c) v1` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      LFT_RS_TAC THEN LFT_RING_LABELS ["e1"] [];
      X_GEN_TAC `z:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `?al. al IN a /\ (rs:B->D) al = ring_mul kb ps (rs (y:B))`
      (X_CHOOSE_THEN `al:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f al x:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      LFT_RS_TAC THEN LFT_RING_LABELS ["e1"] []];
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `vn:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")) o CONJUNCT2) THEN
    EXISTS_TAC `vn:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "e1" SUBST1_TAC THEN LFT_RS_TAC THEN LFT_RING_WITH []]);;

(* ------------------------------------------------------------------------- *)
(* The certificate. ee in a with rs(ee) <> 0 carries the kernel of rs on a   *)
(* into pq a; um in nm, um' in nm', both in a, um um' - 1 in pq a + ee a.    *)
(* For vn in nm, vn' in nm' put g = um + ee vn, g' = um' + ee vn'. Then      *)
(* g g' - 1 = pq al + ee bt with bt in a (the products of nm and nm' lie in  *)
(* a); if rs(g) rs(g') = 1 then rs(ee) rs(bt) = 0, so rs(bt) = 0 and ee bt   *)
(* lies in pq a: g g' = 1 modulo pq a.                                       *)
(* ------------------------------------------------------------------------- *)

let S3E_CERTIFICATE = prove
 (`!(r:A ring) (f:B ring) (h:A->B) a nm nm' w0 (kb:D ring) (rs:B->D)
    pq ee um um' vn vn'.
     field f /\ ring_homomorphism (r,f) h /\ a subring_of f /\
     (!c. c IN ring_carrier r ==> h c IN a) /\
     chart_invertible (r,f) h a (nm,nm') /\
     w0 subring_of f /\ a SUBSET w0 /\ nm SUBSET w0 /\ nm' SUBSET w0 /\
     integral_domain kb /\
     ring_homomorphism (subring_generated f w0,kb) rs /\
     pq IN a /\ rs pq = ring_0 kb /\ ee IN a /\ ~(rs ee = ring_0 kb) /\
     (!t. t IN a /\ rs t = ring_0 kb
          ==> ?s. s IN a /\ ring_mul f ee t = ring_mul f pq s) /\
     um IN nm /\ um IN a /\ um' IN nm' /\ um' IN a /\
     vn IN nm /\ vn' IN nm' /\
     (?al be. al IN a /\ be IN a /\
              ring_sub f (ring_mul f um um') (ring_1 f) =
              ring_add f (ring_mul f pq al) (ring_mul f ee be)) /\
     ring_mul kb (rs (ring_add f um (ring_mul f ee vn)))
                 (rs (ring_add f um' (ring_mul f ee vn'))) = ring_1 kb
     ==> ?ct. ct IN a /\
              ring_mul f (ring_add f um (ring_mul f ee vn))
                         (ring_add f um' (ring_mul f ee vn')) =
              ring_add f (ring_1 f) (ring_mul f pq ct)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LFT_LABEL_EQ_TAC "cg" `ring_sub f (ring_mul f um um') (ring_1 f):B` THEN
  LFT_LABEL_EQ_TAC "rr"
   `ring_mul kb ((rs:B->D) (ring_add f um (ring_mul f ee vn)))
                (rs (ring_add f um' (ring_mul f ee vn')))` THEN
  LFT_RS_CHART_TAC THEN
  SUBGOAL_THEN
   `?bt. bt IN a /\
         ring_sub f (ring_mul f (ring_add f um (ring_mul f ee vn))
                                (ring_add f um' (ring_mul f ee vn')))
                    (ring_1 f) =
         ring_add f (ring_mul f pq al) (ring_mul f ee (bt:B))`
  (X_CHOOSE_THEN `bt:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dc")))
  THENL
   [EXISTS_TAC
     `ring_add f be
       (ring_add f (ring_mul f um vn')
         (ring_add f (ring_mul f vn um')
                     (ring_mul f ee (ring_mul f vn vn')))):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["cg"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) bt = ring_0 kb` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) ee`; `(rs:B->D) bt`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "rr" MP_TAC THEN
    USE_THEN "dc" (MP_TAC o AP_TERM `rs:B->D`) THEN LFT_RS_TAC THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      LFT_RING_WITH [th1; th2; ASSUME `(rs:B->D) pq = ring_0 kb`]));
    ALL_TAC] THEN
  SUBGOAL_THEN `?s. s IN a /\ ring_mul f ee bt = ring_mul f pq (s:B)`
  (X_CHOOSE_THEN `s:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "as")))
  THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_add f al s:B` THEN
  CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["dc"; "as"] []]);;

(* ------------------------------------------------------------------------- *)
(* The overlap. A datum with p = h pu, a bundle inside w0, rs p = 0; ea in   *)
(* a1 with rs(ea) <> 0 carries the kernel of rs on a1 into p a1, and         *)
(* eb = w^m ea in a2; um1, um1', um2 are 1 modulo (p, ea) and (p, eb) in     *)
(* their charts. If g1 = um1 + ea vn1 and g2 = um2 + eb vn2 have the same    *)
(* residue, then tt = g1 - g2 is p times a section over the overlap.         *)
(* Proof: tt lies in the module n12 of the bundle over a12, and              *)
(* tt um1' = p x1 + ea x2, um1 um1' - 1 = p x3 + ea x4 with x1, x2 in a12    *)
(* and x3, x4 in a1. For y in n1':                                           *)
(*   tt y = (um1 y)(tt um1') - (y tt)(um1 um1' - 1) = p ya + ea yb           *)
(* with ya, yb in a12; rs(tt y) = 0 gives rs(yb) = 0; j^k yb lies in a1 for  *)
(* some k and has residue 0, so ea j^k yb lies in p a1 and ea yb in p a12.   *)
(* So tt y lies in p a12 for every y of n1', and                             *)
(* CHART_INVERTIBLE_MULTIPLE gives tt = p zt with zt in n12.                 *)
(* ------------------------------------------------------------------------- *)

let S3E_OVERLAP = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' w0
    (kb:D ring) (rs:B->D) ea eb m um1 um1' um2 vn1 vn2.
     lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
     lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
     w0 subring_of f /\ a12 SUBSET w0 /\
     n1 SUBSET w0 /\ n1' SUBSET w0 /\ n2 SUBSET w0 /\
     integral_domain kb /\
     ring_homomorphism (subring_generated f w0,kb) rs /\
     rs (h pu) = ring_0 kb /\
     ea IN a1 /\ eb IN a2 /\ eb = ring_mul f (ring_pow f w m) ea /\
     ~(rs ea = ring_0 kb) /\
     (!t. t IN a1 /\ rs t = ring_0 kb
          ==> ?s. s IN a1 /\ ring_mul f ea t = ring_mul f (h pu) s) /\
     um1 IN n1 /\ um1 IN a1 /\ um1' IN n1' /\ um1' IN a1 /\
     um2 IN n2 /\ um2 IN a2 /\
     (?al be. al IN a1 /\ be IN a1 /\
              ring_sub f um1 (ring_1 f) =
              ring_add f (ring_mul f (h pu) al) (ring_mul f ea be)) /\
     (?al be. al IN a1 /\ be IN a1 /\
              ring_sub f um1' (ring_1 f) =
              ring_add f (ring_mul f (h pu) al) (ring_mul f ea be)) /\
     (?al be. al IN a2 /\ be IN a2 /\
              ring_sub f um2 (ring_1 f) =
              ring_add f (ring_mul f (h pu) al) (ring_mul f eb be)) /\
     vn1 IN n1 /\ vn2 IN n2 /\
     rs (ring_add f um1 (ring_mul f ea vn1)) =
     rs (ring_add f um2 (ring_mul f eb vn2))
     ==> ?zt kt. zt IN ring_carrier f /\
                 ring_mul f (ring_pow f j kt) zt IN n1 /\
                 ring_sub f (ring_add f um1 (ring_mul f ea vn1))
                            (ring_add f um2 (ring_mul f eb vn2)) =
                 ring_mul f (h pu) zt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l)
       [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 13; 14; 15; 16; 17; 18; 19;
        20; 24; 25]) THEN
    X_CHOOSE_THEN `al1:B` (X_CHOOSE_THEN `be1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1")))) (el 21 l) THEN
    X_CHOOSE_THEN `al3:B` (X_CHOOSE_THEN `be3:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c3")))) (el 22 l) THEN
    X_CHOOSE_THEN `al2:B` (X_CHOOSE_THEN `be2:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2")))) (el 23 l) THEN
    LABEL_TAC "rq" (el 26 l) THEN
    SUBST_ALL_TAC (el 12 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_OVERLAP_MODULE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `n12 = {z:B | z IN ring_carrier f /\
                 ?e. ring_mul f (ring_pow f j e) z IN n1}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:B. z IN n12
          ==> z IN ring_carrier f /\
              ?e. ring_mul f (ring_pow f j e) z IN n1`
  (LABEL_TAC "n12") THENL
   [EXPAND_TAC "n12" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN LFT_RS_RULES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC
   `tt:B = ring_sub f (ring_add f um1 (ring_mul f ea vn1))
                      (ring_add f um2
                        (ring_mul f (ring_mul f (ring_pow f w m) ea)
                                    vn2))` THEN
  FIRST_X_ASSUM(LABEL_TAC "tt" o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    fst(dest_var(rhs(concl th))) = "tt")) THEN
  SUBGOAL_THEN `(tt:B) IN n12 /\ tt IN w0 /\ tt IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) tt = ring_0 kb` ASSUME_TAC THENL
   [USE_THEN "rq" MP_TAC THEN
    USE_THEN "tt" (MP_TAC o AP_TERM `rs:B->D`) THEN LFT_RS_TAC THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> LFT_RING_WITH [th1; th2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 x4. x3 IN a1 /\ x4 IN a1 /\
            ring_sub f (ring_mul f um1 um1') (ring_1 f) =
            ring_add f (ring_mul f ((h:A->B) pu) x3) (ring_mul f ea (x4:B))`
  (X_CHOOSE_THEN `x3:B` (X_CHOOSE_THEN `x4:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s2"))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_add f (ring_mul f al1 um1') al3:B`;
      `ring_add f (ring_mul f be1 um1') be3:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["c1"; "c3"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x1 x2. x1 IN a12 /\ x2 IN a12 /\
            ring_mul f tt um1' =
            ring_add f (ring_mul f ((h:A->B) pu) x1) (ring_mul f ea (x2:B))`
  (X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1"))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mul f (ring_sub f al1 al2) um1':B`;
      `ring_add f
        (ring_mul f (ring_sub f be1 (ring_mul f (ring_pow f w m) be2)) um1')
        (ring_mul f um1'
          (ring_sub f vn1 (ring_mul f (ring_pow f w m) vn2))):B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["tt"; "c1"; "c2"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN n1'
          ==> ?s. s IN a12 /\ ring_mul f tt y = ring_mul f ((h:A->B) pu) s`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul f um1 y IN (a1:B->bool) /\
      ring_mul f y tt IN (a12:B->bool) /\ (y:B) IN w0`
    STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `?ya yb. ya IN a12 /\ yb IN a12 /\
              ring_mul f tt y =
              ring_add f (ring_mul f ((h:A->B) pu) ya) (ring_mul f ea (yb:B))`
    (X_CHOOSE_THEN `ya:B` (X_CHOOSE_THEN `yb:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dc"))))) THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_sub f (ring_mul f (ring_mul f um1 y) x1)
                    (ring_mul f (ring_mul f y tt) x3):B`;
        `ring_sub f (ring_mul f (ring_mul f um1 y) x2)
                    (ring_mul f (ring_mul f y tt) x4):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["s1"; "s2"] []];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rs:B->D) yb = ring_0 kb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) ea`; `(rs:B->D) yb`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "dc" (MP_TAC o AP_TERM `rs:B->D`) THEN LFT_RS_TAC THEN
      DISCH_THEN(fun th1 -> LFT_RING_WITH
       [th1; ASSUME `(rs:B->D) tt = ring_0 kb`;
        ASSUME `(rs:B->D) ((h:A->B) pu) = ring_0 kb`]);
      ALL_TAC] THEN
    SUBGOAL_THEN `?k4. ring_mul f (ring_pow f j k4) yb IN (a1:B->bool)`
    (X_CHOOSE_TAC `k4:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `?s. s IN a1 /\
          ring_mul f ea (ring_mul f (ring_pow f j k4) yb) =
          ring_mul f ((h:A->B) pu) (s:B)`
    (X_CHOOSE_THEN `s:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "as")))
    THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        LFT_RS_TAC THEN
        LFT_RING_WITH [ASSUME `(rs:B->D) yb = ring_0 kb`]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add f ya (ring_mul f (ring_pow f w k4) s):B` THEN
    CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_RING_LABELS ["dc"; "as"] [LFT_JW_THM `k4:num`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `a12:B->bool`;
    `n1:B->bool`; `n1':B->bool`; `n12:B->bool`; `(h:A->B) pu`; `tt:B`]
   CHART_INVERTIBLE_MULTIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[chart_invertible]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:B`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  USE_THEN "n12" (MP_TAC o SPEC `zt:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `kt:num`)) THEN
  MAP_EVERY EXISTS_TAC [`zt:B`; `kt:num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_s3_alg_saved_interface;;
type_invention_error := mg_g6_s3_alg_saved_tie;;
