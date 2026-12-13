(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE PARTS OF THE TORSION OF      *)
(* J_0(N p) DO NOT DEPEND ON THE COVERING.                                   *)
(*                                                                           *)
(* The finite, the toric and the extending part of the torsion of J_0(N p)   *)
(* at a place over p (mg_ip_fin, mg_ip_toric, mg_ip_finpart of FLT/          *)
(* mg_ip_defs.ml) are defined from the chart domains and the place maps of a *)
(* CHOSEN covering with two components of the function field of X_0(N p)     *)
(* (mg_ip_cover). This file shows that every covering of that field whose    *)
(* two charts are those of a prolongation tuple gives the same parts, so     *)
(* that a statement on good classes can be proved for a covering with        *)
(* further properties and then holds for the chosen one.                     *)
(*  - X0NQ_TUPLE_CHARTS: the two valuation rings of a prolongation tuple     *)
(*    (FLT/modcurve_prolongtuple.ml) at the level N q and their              *)
(*    residue maps into the function field of X_0(N) over the residue field  *)
(*    do not depend on the tuple: w1 is the localized modular ring of the    *)
(*    level N q with its reduction, w2 its image under the Atkin-Lehner      *)
(*    involution.                                                            *)
(*  - X0NQ_COVER_INDEPENDENT: two coverings with two components of the       *)
(*    function field of X_0(N q) over a field of characteristic 0, whose     *)
(*    charts are those of two prolongation tuples, with one set of nodes for *)
(*    all four charts and the second node of each pair a function of the     *)
(*    first: the chart domains are equal, the place maps agree on them, and  *)
(*    the reductions of a divisor, the admissible divisors, the good         *)
(*    classes, the specialization and the three parts of the classes killed  *)
(*    by n are the same (CURVE_COVER_SAME_CHARTS and                         *)
(*    CURVE_COVER_SAME_CHARTS_PARTS of FLT/mg_cover_same_charts.ml; the      *)
(*    group of divisor classes of degree 0 is divisible in characteristic    *)
(*    0: CURVE_COVER_PIC0_DIVISIBLE of FLT/mg_cover_lift.ml).                *)
(*  - MG_IP_PARTS_EXPLICIT: if an instance mg_ip_instance exists, then for   *)
(*    every covering of the function field of X_0(N p) over the residue      *)
(*    field of the place, with the supersingular places as nodes, the pairs  *)
(*    (x, Frobenius x) and charts from a prolongation tuple, the good        *)
(*    classes and the specialization of the chosen instance are those of     *)
(*    that covering, and mg_ip_fin, mg_ip_toric, mg_ip_finpart are its       *)
(*    three parts.                                                           *)
(*                                                                           *)
(* The needs lines, with a name that needs each: FLT/                        *)
(* mg_cover_same_charts.ml (CURVE_COVER_SAME_CHARTS), FLT/                   *)
(* mg_cover_lift.ml (CURVE_COVER_PIC0_DIVISIBLE), FLT/mg_ip_defs.ml          *)
(* (mg_ip_cover, prolongation_tuple; the numeral priorities are set before   *)
(* this line, so that the files it still reads are read under an order in    *)
(* which they are read elsewhere). The file pins the numeral priorities      *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)

let mg_ip_indep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_same_charts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift.ml";;
(* the files that the next line still reads are read with complex on     *)
(* top, then real, num, int: as in a first load of that file             *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := true;;

let mg_ip_indep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A rule. For an implication !xs. A1 /\ .. /\ Am ==> C whose first n        *)
(* antecedent conjuncts hold all the variables, and theorems of these n      *)
(* conjuncts: the implication at that instance. The instance is found by     *)
(* first order matching of the n conjuncts, and the beta-redexes that the    *)
(* instantiation makes are reduced.                                          *)
(* ------------------------------------------------------------------------- *)

let mg_ip_inst_first n ith ths =
  let th0 = SPEC_ALL ith in
  let rec pre j l = if j = 0 then [] else hd l :: pre (j - 1) (tl l) in
  let pat = list_mk_conj (pre n (conjuncts (lhand (concl th0))))
  and tm = list_mk_conj (map concl ths) in
  CONV_RULE (DEPTH_CONV BETA_CONV) (INSTANTIATE (term_match [] pat tm) th0);;

(* ========================================================================= *)
(* THE CHARTS OF A PROLONGATION TUPLE.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two prolongation tuples at the level N q (over any two residue fields kr  *)
(* and kr' of v) have the same valuation rings, and their residue maps       *)
(* agree after the passage iota to the function field over k.                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_CHARTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A)
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2
    (kr':D ring) (res':B->D) redbar' iota' w1' r1' w2' r2'.
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        prolongation_tuple k k0 hq q N v red (kr',res')
          (redbar',iota',(w1',r1'),(w2',r2'))
        ==> (!f. f IN w1' <=> f IN w1) /\
            (!f. f IN w1 ==> (iota' o r1') f = (iota o r1) f) /\
            (!f. f IN w2' <=> f IN w2) /\
            (!f. f IN w2 ==> (iota' o r2') f = (iota o r2) f)`,
  let sub lab = USE_THEN lab (fun th -> SMT_TAC
    [REWRITE_RULE[regular_prolongation; valuation_subring; subring_of;
                  SUBSET] th]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> let c = CONJUNCTS th in
      LABEL_TAC "p1" (el 4 c) THEN LABEL_TAC "p2" (el 5 c) THEN
      LABEL_TAC "i1" (el 7 c) THEN LABEL_TAC "i2" (el 8 c) THEN
      LABEL_TAC "s2" (el 9 c) THEN LABEL_TAC "m1" (el 10 c))
   (fun th -> let c = CONJUNCTS th in
      LABEL_TAC "p1'" (el 4 c) THEN LABEL_TAC "p2'" (el 5 c) THEN
      LABEL_TAC "i1'" (el 7 c) THEN LABEL_TAC "i2'" (el 8 c) THEN
      LABEL_TAC "s2'" (el 9 c) THEN LABEL_TAC "m1'" (el 10 c))) THEN
  (* the four rings lie in the field of the level N q *)
  SUBGOAL_THEN
   `(!f. f IN w1
         ==> f IN ring_carrier
                   (modular_function_field_bar (k0:B ring) hq (N * q))) /\
    (!f. f IN w2
         ==> f IN ring_carrier (modular_function_field_bar k0 hq (N * q))) /\
    (!f. f IN w1'
         ==> f IN ring_carrier (modular_function_field_bar k0 hq (N * q))) /\
    (!f. f IN w2'
         ==> f IN ring_carrier (modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [sub "p1"; sub "p2"; sub "p1'"; sub "p2'"];
    ALL_TAC] THEN
  (* the Atkin-Lehner involution maps that field into itself *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier (modular_function_field_bar (k0:B ring) hq (N * q))
        ==> atkin_lehner_bar k0 hq N q x IN
            ring_carrier (modular_function_field_bar k0 hq (N * q))`
  (LABEL_TAC "al") THENL
   [REWRITE_TAC[modular_function_field_bar; ATKIN_LEHNER_BAR;
                BASE_CHANGE_AUT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. f IN w1' <=>
         f IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)) /\
    (!f. f IN w2' <=>
         f IN (w2:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* TWO COVERINGS OF THE FUNCTION FIELD OF X_0(N q).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two coverings with two components of the function field of X_0(N q) over  *)
(* k0, of characteristic 0, with the residue curve (fb,s), whose charts are  *)
(* the valuation rings of two prolongation tuples with the residue maps      *)
(* iota o r1, iota o r2; one set of nodes serves both charts of both         *)
(* coverings, and node pairs of the two coverings with the same first node   *)
(* have the same second node. Then the chart domains are equal, the place    *)
(* maps agree on them, and what is defined from them is the same for both    *)
(* coverings.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_INDEPENDENT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) fb s nodes
    abv pv (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2
    dom1 pm1 dom2 pm2 mm adom t1 t2 qe wd xs xt
    abv' pv' (kr':D ring) (res':B->D) redbar' iota' w1' r1' w2' r2'
    dom1' pm1' dom2' pm2' mm' adom' t1' t2' qe' wd' xs' xt'.
        ring_char k0 = 0 /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        curve_two_component_covering
          (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
          (v,abv,pv) (fb,s)
          (w1,iota o r1) (dom1,nodes,pm1) (w2,iota o r2) (dom2,nodes,pm2)
          mm (adom,t1,t2,qe,wd) (xs,xt) /\
        prolongation_tuple k k0 hq q N v red (kr',res')
          (redbar',iota',(w1',r1'),(w2',r2')) /\
        curve_two_component_covering
          (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
          (v,abv',pv') (fb,s)
          (w1',iota' o r1') (dom1',nodes,pm1')
          (w2',iota' o r2') (dom2',nodes,pm2')
          mm' (adom',t1',t2',qe',wd') (xs',xt') /\
        (!e e'. e < mm /\ e' < mm' /\ xs e = xs' e' ==> xt e = xt' e')
        ==> dom1' = dom1 /\ dom2' = dom2 /\
            (!P. P IN dom1 ==> pm1' P = pm1 P) /\
            (!P. P IN dom2 ==> pm2' P = pm2 P) /\
            (!d. curve_chart_reduction (dom1',pm1') d =
                 curve_chart_reduction (dom1,pm1) d) /\
            (!d. curve_chart_reduction (dom2',pm2') d =
                 curve_chart_reduction (dom2,pm2) d) /\
            (!d. curve_cover_admissible v (fb,s) (dom1',pm1') (dom2',pm2')
                   d <=>
                 curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d) /\
            (!x. curve_cover_good_class
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1',pm1') (dom2',pm2')
                   x <=>
                 curve_cover_good_class
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1,pm1) (dom2,pm2) x) /\
            (!gs x. curve_cover_sp
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) v (fb,s) (dom1',pm1') (dom2',pm2')
                      gs x =
                    curve_cover_sp
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) v (fb,s) (dom1,pm1) (dom2,pm2)
                      gs x) /\
            (!n. curve_cover_fin
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1',pm1') (dom2',pm2') n =
                 curve_cover_fin
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1,pm1) (dom2,pm2) n) /\
            (!n. curve_cover_toric
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1',pm1') (dom2',pm2') n =
                 curve_cover_toric
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) v (fb,s) (dom1,pm1) (dom2,pm2) n) /\
            (!ig n. curve_cover_finpart
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) v (fb,s) (dom1',pm1') (dom2',pm2')
                      ig n =
                    curve_cover_finpart
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) v (fb,s) (dom1,pm1) (dom2,pm2)
                      ig n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ch tu cov tu' cov' xx" THEN
  USE_THEN "tu" (fun a -> USE_THEN "tu'" (fun b ->
    MP_TAC(MATCH_MP X0NQ_TUPLE_CHARTS (CONJ a b)))) THEN
  INTRO_TAC "e1 m1 e2 m2" THEN
  (* the classes of degree 0 are divisible *)
  SUBGOAL_THEN
   `!n x. ~(n = 0) /\
          x IN group_carrier
                (curve_pic0
                  (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0))
          ==> ?y. y IN group_carrier
                        (curve_pic0
                          (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0)) /\
                  group_pow
                    (curve_pic0
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0)) y n = x`
  (LABEL_TAC "dv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_PIC0_DIVISIBLE) th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the node pairs of each covering are node pairs of the other *)
  SUBGOAL_THEN
   `(!e. e < mm'
         ==> ?e0. e0 < mm /\
                  (xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool) e0 =
                  xs' e /\
                  (xt:num->(((1->num)->A)#((1->num)->A)->bool)->bool) e0 =
                  xt' e) /\
    (!e. e < mm
         ==> ?e0. e0 < mm' /\
                  (xs':num->(((1->num)->A)#((1->num)->A)->bool)->bool) e0 =
                  xs e /\
                  (xt':num->(((1->num)->A)#((1->num)->A)->bool)->bool) e0 =
                  xt e)`
  (CONJUNCTS_THEN2 (LABEL_TAC "np") (LABEL_TAC "np'")) THENL
   [CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THENL
     [USE_THEN "cov'" (MP_TAC o SPEC `e:num` o last o CONJUNCTS o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
      USE_THEN "cov" (MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th o CONJUNCT1)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e0:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "xx" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cov" (MP_TAC o SPEC `e:num` o last o CONJUNCTS o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
      USE_THEN "cov'" (MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th o CONJUNCT1)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e0:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "xx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "cov'" (fun c' ->
    MP_TAC(mg_ip_inst_first 2 CURVE_COVER_SAME_CHARTS [c; c']))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(LABEL_TAC "t1") THEN
  USE_THEN "cov" (fun c -> USE_THEN "cov'" (fun c' ->
    MP_TAC(mg_ip_inst_first 2 CURVE_COVER_SAME_CHARTS_PARTS [c; c']))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(LABEL_TAC "t2") THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [USE_THEN "t1" (fun th -> FIRST(map MATCH_ACCEPT_TAC (CONJUNCTS th)));
    USE_THEN "t2" (fun th -> FIRST(map MATCH_ACCEPT_TAC (CONJUNCTS th)))]);;

(* ========================================================================= *)
(* THE CHOSEN INSTANCE AT A PLACE OVER p.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If an instance exists, the good classes, the specialization and the three *)
(* parts of the chosen instance are those of every covering of the function  *)
(* field of X_0(N p) with the residue curve X_0(N) over the residue field of *)
(* the place, the supersingular places as nodes, the node pairs (x,          *)
(* Frobenius x), and charts from a prolongation tuple.                       *)
(* ------------------------------------------------------------------------- *)

let MG_IP_PARTS_EXPLICIT = prove
 (`!(k:A ring) (h:real->A) N p v m abv' pv' (kr:C ring) (res:A->C)
    redbar' iota' w1' r1' w2' r2' dom1' pm1' dom2' pm2'
    mm' adom' t1' t2' qe' wd' xs'.
        algebraic_extension (rational_field,k) h /\
        (?c d. mg_ip_instance k h N p (v,m) c d) /\
        prolongation_tuple (quotient_ring (subring_generated k v) m) k h p N
          v (ring_coset (subring_generated k v) m) (kr,res)
          (redbar',iota',(w1',r1'),(w2',r2')) /\
        curve_two_component_covering
          (k,modular_function_field_bar k h (N * p)) (laurent_const k)
          (v,abv',pv')
          (x0_function_field (quotient_ring (subring_generated k v) m) N,
           laurent_const (quotient_ring (subring_generated k v) m) o
           ring_coset (subring_generated k v) m)
          (w1',iota' o r1')
          (dom1',ss_places p N (quotient_ring (subring_generated k v) m),
           pm1')
          (w2',iota' o r2')
          (dom2',ss_places p N (quotient_ring (subring_generated k v) m),
           pm2')
          mm' (adom',t1',t2',qe',wd')
          (xs',
           (\e. IMAGE
                 (FST(arith_frob_c (quotient_ring (subring_generated k v) m)
                        p N))
                 (xs' e)))
        ==> (!x. curve_cover_good_class
                   (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                   v
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N,
                    laurent_const (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m)
                   (FST(FST(mg_ip_cover k h N p (v,m))))
                   (SND(FST(mg_ip_cover k h N p (v,m)))) x <=>
                 curve_cover_good_class
                   (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                   v
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N,
                    laurent_const (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m)
                   (dom1',pm1') (dom2',pm2') x) /\
            (!gs x. curve_cover_sp
                      (k,modular_function_field_bar k h (N * p))
                      (laurent_const k) v
                      (x0_function_field
                         (quotient_ring (subring_generated k v) m) N,
                       laurent_const
                         (quotient_ring (subring_generated k v) m) o
                       ring_coset (subring_generated k v) m)
                      (FST(FST(mg_ip_cover k h N p (v,m))))
                      (SND(FST(mg_ip_cover k h N p (v,m)))) gs x =
                    curve_cover_sp
                      (k,modular_function_field_bar k h (N * p))
                      (laurent_const k) v
                      (x0_function_field
                         (quotient_ring (subring_generated k v) m) N,
                       laurent_const
                         (quotient_ring (subring_generated k v) m) o
                       ring_coset (subring_generated k v) m)
                      (dom1',pm1') (dom2',pm2') gs x) /\
            (!n. mg_ip_fin k h N p (v,m) n =
                 curve_cover_fin
                   (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                   v
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N,
                    laurent_const (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m)
                   (dom1',pm1') (dom2',pm2') n) /\
            (!n. mg_ip_toric k h N p (v,m) n =
                 curve_cover_toric
                   (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                   v
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N,
                    laurent_const (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m)
                   (dom1',pm1') (dom2',pm2') n) /\
            (!n. mg_ip_finpart k h N p (v,m) n =
                 curve_cover_finpart
                   (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                   v
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N,
                    laurent_const (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m)
                   (dom1',pm1') (dom2',pm2')
                   (IMAGE (laurent_coeffmap (k,k))
                          (group_carrier
                            (inertia_group (rational_field,k) h
                               (subring_generated k v) m))) n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "alg inst tu' cov'" THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0` (LABEL_TAC "ch") THENL
   [USE_THEN "alg" (MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o
      MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPLICIT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") (fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "tu" (el 3 c) THEN LABEL_TAC "cov" (el 4 c))) THEN
  USE_THEN "ceq" (fun th ->
    REWRITE_TAC[MATCH_MP MG_IP_PARTS th; th; FST; SND]) THEN
  USE_THEN "ch" (fun ch -> USE_THEN "tu'" (fun a ->
   USE_THEN "cov'" (fun b -> USE_THEN "tu" (fun c ->
    USE_THEN "cov" (fun d ->
      MP_TAC(mg_ip_inst_first 5 X0NQ_COVER_INDEPENDENT
              [ch; a; b; c; d])))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC (CONJUNCTS th)))]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_indep_saved_interface;;
type_invention_error := mg_ip_indep_saved_tie;;
