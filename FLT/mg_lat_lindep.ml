(* ========================================================================= *)
(* Linear independence of the Hecke operators on the rational Tate module of *)
(* J_1(M) over the p-adic numbers, from the period lattice.                  *)
(*                                                                           *)
(* The operators of the Hecke algebra act on the Tate vectors of the real    *)
(* torus by the integer matrices N t of JONE_COMPLEX_HECKE_REAL_TORUS. An    *)
(* integer combination of the matrices N (t i) that vanishes belongs to the  *)
(* combination of the t i that kills J_1(M): the combination acts on the     *)
(* torus through the powers of the values (JONE_HECKE_MODULE_INTEGER_        *)
(* COMBINATION) and J_1(M) over k embeds into the torus compatibly with the  *)
(* Hecke algebra. So integer independence on J_1(M) gives the independence   *)
(* of the matrices, and RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT (in the   *)
(* form for a family of Tate vectors) gives the p-adic independence:         *)
(* LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE.                                *)
(* ========================================================================= *)

let mg_lat_lindep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_rank.ml";;
type_invention_error := true;;

let mg_lat_lindep_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mglp_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mglp_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* A variant of prove without its test on the hypotheses of the result:      *)
(* the theorem proved with it has none.                                      *)

let mg_lat_lindep_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_lat_lindep_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT for an injective family xv of  *)
(* elements of the Tate module indexed by a finite set ks, with the integer  *)
(* matrices indexed by ks.                                                   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT_FAMILY = prove
 (`!(gr:A group) p (II:I->bool) (op:I->A->A) (xv:K->num->A) (ks:K->bool)
    (N:I->K->K->int) (js:J->bool) (t:J->I).
        (prime p /\ abelian_group gr /\ FINITE ks /\
         (!k. k IN ks ==> xv k IN group_carrier (tate_module gr p)) /\
         (!k k'. k IN ks /\ k' IN ks /\ xv k = xv k' ==> k = k') /\
         (!c. (!k. k IN ks ==> c k < p) /\
              group_sum gr ks (\k. group_pow gr (xv k 1) (c k)) = group_id gr
              ==> !k. k IN ks ==> c k = 0) /\
         FINITE js /\ (!j. j IN js ==> t j IN II) /\
         (!i x m. i IN II /\ x IN ks
                  ==> op i (xv x m) =
                      group_sum gr ks
                       (\y. group_zpow gr (xv y m) (N i x y)))) /\
        (!a. (!x y. x IN ks /\ y IN ks
                    ==> isum js (\j. a j * N (t j) x y) = &0)
             ==> !j. j IN js ==> a j = &0)
        ==> !c. (!j. j IN js
                     ==> c j IN ring_carrier (padic_number_field p)) /\
                (!y. y IN group_carrier (FST (rational_tate_module gr p))
                     ==> group_sum (FST (rational_tate_module gr p)) js
                          (\j. SND (rational_tate_module gr p) (c j)
                                (\m. op (t j) (y m))) =
                         group_id (FST (rational_tate_module gr p)))
                ==> !j. j IN js ==> c j = ring_0 (padic_number_field p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tate")
     (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "t")
        (LABEL_TAC "f"))))))))) (LABEL_TAC "int")) THEN
  USE_THEN "inj" (X_CHOOSE_THEN `kx:(num->A)->K` (LABEL_TAC "kx") o
    GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `II:I->bool`; `op:I->A->A`;
    `IMAGE (xv:K->num->A) ks`;
    `\(i:I) (x:num->A) (y:num->A). (N:I->K->K->int) i (kx x) (kx y)`;
    `js:J->bool`; `t:J->I`]
   RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:(num->A)->num` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL
       [`gr:A group`; `xv:K->num->A`;
        `\x:num->A. group_pow gr (x 1) ((c:(num->A)->num) x)`;
        `ks:K->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      USE_THEN "ind" (fun th -> ACCEPT_TAC(BETA_RULE(SPEC
        `\k:K. (c:(num->A)->num) ((xv:K->num->A) k)` th)));
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:I`; `x:num->A`; `m:num`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:K`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      MP_TAC(ISPECL
       [`gr:A group`; `xv:K->num->A`;
        `\y:num->A. group_zpow gr (y m)
                     ((N:I->K->K->int) i (kx ((xv:K->num->A) k)) (kx y))`;
        `ks:K->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      REMOVE_THEN "f" (MP_TAC o SPECL [`i:I`; `k:K`; `m:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "kx" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  X_GEN_TAC `a:J->int` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "van") THEN REMOVE_THEN "int" MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
  REMOVE_THEN "van" (MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:K`) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "kx" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The action of an integer combination of elements of the Hecke algebra on  *)
(* J_1(M): the product of the powers of the values.                          *)
(* ------------------------------------------------------------------------- *)

let JONE_HECKE_MODULE_INTEGER_COMBINATION = prove
 (`!(k:B ring) (h:real->B) M n (a:num->int)
    (t:num->((num+num)->num)->int) z.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        (!i. i < n ==> t i IN ring_carrier hecke_alg_one) /\
        z IN group_carrier(jone k h M)
        ==> hecke_module_one_bar k h M
             (ring_sum hecke_alg_one {i | i < n}
               (\i. ring_mul hecke_alg_one
                     (ring_of_int hecke_alg_one (a i)) (t i))) z =
            group_sum (jone k h M) {i | i < n}
             (\i. group_zpow (jone k h M)
                   (hecke_module_one_bar k h M (t i) z) (a i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let fk,t1 = CONJ_PAIR th in
  let rhk,t2 = CONJ_PAIR t1 in
  let mnz,t3 = CONJ_PAIR t2 in
  let tin,zin = CONJ_PAIR t3 in
  let rules = CONJUNCTS(MATCH_MP JONE_HECKE_MODULE_RULES
   (end_itlist CONJ [fk; rhk; mnz])) in
  let r0 = el 0 rules and radd = el 1 rules and rmul = el 2 rules
  and rhom = el 5 rules in
  let hom' = REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
   rhom in
  let fek = SPECL [`h:real->B`; `M:num`]
   (MATCH_MP X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION fk) in
  let flk = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fek)) in
  let abk = REWRITE_RULE[GSYM jone]
   (ISPECL [`k:B ring`; `laurent_const (k:B ring)`]
     (MATCH_MP ABELIAN_CURVE_PIC0 flk)) in
  SUBGOAL_THEN
   `module hecke_alg_one
     (jone (k:B ring) (h:real->B) M,hecke_module_one_bar k h M)`
  (fun md ->
    MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) (h:real->B) M`;
      `hecke_module_one_bar (k:B ring) (h:real->B) M`; `{i:num | i < n}`;
      `\i:num. ring_mul hecke_alg_one
                (ring_of_int hecke_alg_one ((a:num->int) i))
                ((t:num->((num+num)->num)->int) i)`;
      `z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     MODULE_RING_SUM_SMUL) THEN
    REWRITE_TAC[md; FINITE_NUMSEG_LT; zin; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC tin THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL md; MATCH_MP MODULE_OF_INT_SMUL md;
                 MATCH_MP MODULE_SMUL md; RING_OF_INT; tin; zin]) THEN
  REWRITE_TAC[module_def; abk] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[hom'];
    MESON_TAC[hom'];
    ACCEPT_TAC radd;
    ACCEPT_TAC rmul;
    REWRITE_TAC[hecke_alg_one; POLY_RING; poly_1; INTEGER_RING] THEN
    SIMP_TAC[r0; GROUP_ZPOW_1]]));;

(* ------------------------------------------------------------------------- *)
(* Elements of the Hecke algebra whose integer combinations act faithfully   *)
(* on J_1(M) give operators on the rational Tate module that are linearly    *)
(* independent over the p-adic numbers.                                      *)
(* ------------------------------------------------------------------------- *)

let LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE = mg_lat_lindep_prove
 (`!(k:B ring) (h:real->B) M p n (t:num->((num+num)->num)->int).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
     hecke_diamond_inputs_all k h M /\ hecke_diamond_commute_bar k h M /\
     (!i. i < n ==> t i IN ring_carrier hecke_alg_one) /\
     (!a. (!x. x IN group_carrier(jone k h M)
               ==> hecke_module_one_bar k h M
                     (ring_sum hecke_alg_one {i | i < n}
                        (\i. ring_mul hecke_alg_one
                               (ring_of_int hecke_alg_one (a i)) (t i))) x =
                   group_id(jone k h M))
          ==> !i. i < n ==> a i = &0)
     ==> !c. (!i. i < n ==> c i IN ring_carrier(padic_number_field p)) /\
             (!y. y IN group_carrier
                        (FST(rational_tate_module (jone k h M) p))
                  ==> group_sum (FST(rational_tate_module (jone k h M) p))
                        {i | i < n}
                        (\i. SND(rational_tate_module (jone k h M) p) (c i)
                               (rational_hecke_rep_one
                                  (hecke_module_one_bar k h M) (t i) y)) =
                      group_id(FST(rational_tate_module (jone k h M) p)))
             ==> !i. i < n ==> c i = ring_0(padic_number_field p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let cs0 = CONJUNCTS th in
  let ac = el 0 cs0 and alg = el 1 cs0 and mnz = el 2 cs0 and pp = el 3 cs0
  and tin = el 6 cs0 and hyp8 = el 7 cs0 in
  let pnz = MATCH_MP PRIME_IMP_NZ pp in
  let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac in
  let rhk = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION alg) in
  let rules = CONJUNCTS(MATCH_MP JONE_HECKE_MODULE_RULES
   (end_itlist CONJ [fk; rhk; mnz])) in
  let rhom = el 5 rules in
  let fek = SPECL [`h:real->B`; `M:num`]
   (MATCH_MP X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION fk) in
  let flk = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fek)) in
  let abk = REWRITE_RULE[GSYM jone]
   (ISPECL [`k:B ring`; `laurent_const (k:B ring)`]
     (MATCH_MP ABELIAN_CURVE_PIC0 flk)) in
  let fe = CONJUNCT1(MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz) in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let abj = REWRITE_RULE[GSYM jone]
   (ISPECL [`complex_ring`; `laurent_const complex_ring`]
     (MATCH_MP ABELIAN_CURVE_PIC0 fl)) in
  let rh = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL]) in
  let ruleC = REWRITE_RULE[FIELD_COMPLEX_RING; rh; mnz]
   (ISPECL [`complex_ring`; `Cx`; `M:num`; `n:num`]
     JONE_HECKE_MODULE_INTEGER_COMBINATION) in
  X_CHOOSE_THEN `g:num`
   (X_CHOOSE_THEN `b:num->(mglp_lc->mglp_lc)->bool` (fun s5a ->
  let inj,s1 = CONJ_PAIR s5a in
  let mb = CONJUNCT1 s1 in
  X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `ee:(num->real)->(mglp_lc->bool)frag->bool`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int` (fun cx ->
  let cs = CONJUNCTS cx in
  let e1j = el 2 cs and e2j = el 3 cs and e3j = el 4 cs
  and ontoj = el 5 cs and opT = el 6 cs in
  let ht = end_itlist CONJ [abj; e1j; e2j; e3j] in
  let powj = MATCH_MP REAL_TORUS_POW ht
  and zpowj = MATCH_MP REAL_TORUS_ZPOW ht
  and sumj = MATCH_MP REAL_TORUS_SUM ht in
  X_CHOOSE_THEN
   `io:((mglp_lb->bool)frag->bool)->(mglp_lc->bool)frag->bool`
   (fun m136 ->
  let hom,m1 = CONJ_PAIR m136 in
  let inj_io,m2 = CONJ_PAIR m1 in
  let tors,equiv = CONJ_PAIR m2 in
  let homc = REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] hom in
  let iocar = CONJUNCT1 homc and ioid = CONJUNCT1(CONJUNCT2 homc) in
  let img = TAC_PROOF
   (([],`!m r. (!k. k IN {k | k < 2 * g} ==> integer(&p pow m * r k))
               ==> ?z. z IN group_carrier (jone (k:B ring) (h:real->B) M) /\
                       (io:((mglp_lb->bool)frag->bool)->
                           (mglp_lc->bool)frag->bool) z =
                       (ee:(num->real)->(mglp_lc->bool)frag->bool) r`),
    MAP_EVERY X_GEN_TAC [`m:num`; `r:num->real`] THEN DISCH_TAC THEN
    MATCH_MP_TAC tors THEN EXISTS_TAC `p EXP m` THEN
    REWRITE_TAC[e1j; EXP_EQ_0; pnz] THEN
    REWRITE_TAC[GSYM powj; e3j] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW]) in
  X_CHOOSE_THEN `xv:num->num->(mglp_lb->bool)frag->bool` (fun xvth ->
  let mono = end_itlist CONJ [pp; abk; hom; inj_io; xvth] in
  let fks = prove
   (`FINITE {k:num | k < 2 * g}`, REWRITE_TAC[FINITE_NUMSEG_LT]) in
  let tate = MATCH_MP REAL_TORUS_TATE_VECTORS (CONJ mono ht) in
  let ind = REWRITE_RULE[IN_ELIM_THM]
   (MATCH_MP REAL_TORUS_TATE_INDEPENDENT (CONJ fks (CONJ mono ht))) in
  let injx = REWRITE_RULE[IN_ELIM_THM]
   (MATCH_MP REAL_TORUS_TATE_INJECTIVE (CONJ mono ht)) in
  let ia = ASSUME
   `(i:((num+num)->num)->int) IN ring_carrier hecke_alg_one` in
  let opf = REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM; IN_ELIM_THM]
   (GEN `i:((num+num)->num)->int` (DISCH (concl ia)
     (MATCH_MP REAL_TORUS_TATE_OPERATOR
       (CONJ
         (end_itlist CONJ
           [fks; MATCH_MP rhom ia;
            REWRITE_RULE[ia] (SPEC `i:((num+num)->num)->int` equiv);
            REWRITE_RULE[ia] (SPEC `i:((num+num)->num)->int` opT)])
         (CONJ mono ht))))) in
  REWRITE_TAC[rational_hecke_rep_one] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `ring_carrier hecke_alg_one`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`;
    `xv:num->num->(mglp_lb->bool)frag->bool`; `{k:num | k < 2 * g}`;
    `N:(((num+num)->num)->int)->num->num->int`; `{i:num | i < n}`;
    `t:num->((num+num)->num)->int`]
   RATIONAL_TATE_MODULE_OPERATORS_INDEPENDENT_FAMILY) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[pp; abk; FINITE_NUMSEG_LT; tate; tin; injx; ind; opf];
    ALL_TAC] THEN
  X_GEN_TAC `a:num->int` THEN DISCH_THEN(LABEL_TAC "van") THEN
  MATCH_MP_TAC hyp8 THEN
  X_GEN_TAC `x:(mglp_lb->bool)frag->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `su = ring_sum hecke_alg_one {i | i < n}
          (\i. ring_mul hecke_alg_one
                (ring_of_int hecke_alg_one ((a:num->int) i))
                ((t:num->((num+num)->num)->int) i))` THEN
  SUBGOAL_THEN `(su:((num+num)->num)->int) IN ring_carrier hecke_alg_one`
  ASSUME_TAC THENL
   [EXPAND_TAC "su" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC inj_io THEN REWRITE_TAC[GROUP_ID; ioid] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun sin -> MATCH_MP_TAC(CONJUNCT1(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE]
     (MATCH_MP rhom sin)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`su:((num+num)->num)->int`; `x:(mglp_lb->bool)frag->bool`] equiv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC
   `(io:((mglp_lb->bool)frag->bool)->(mglp_lc->bool)frag->bool) x`
   ontoj) THEN
  ASM_SIMP_TAC[iocar] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->real` SUBST1_TAC) THEN
  EXPAND_TAC "su" THEN
  MP_TAC(ISPECL
   [`a:num->int`; `t:num->((num+num)->num)->int`;
    `(ee:(num->real)->(mglp_lc->bool)frag->bool) r`] ruleC) THEN
  REWRITE_TAC[tin; e1j] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `group_sum (jone complex_ring Cx M) {i | i < n}
     (\i. group_zpow (jone complex_ring Cx M)
           (hecke_module_one_bar complex_ring Cx M
             ((t:num->((num+num)->num)->int) i)
             ((ee:(num->real)->(mglp_lc->bool)frag->bool) r))
           ((a:num->int) i)) =
    group_sum (jone complex_ring Cx M) {i | i < n}
     (\i. ee (\k. real_of_int (a i) *
                  sum {x | x < 2 * g}
                   (\x. r x *
                        real_of_int
                         ((N:(((num+num)->num)->int)->num->num->int)
                          (t i) x k))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun ilt ->
      REWRITE_TAC[MATCH_MP opT (MATCH_MP tin ilt)]) THEN
    REWRITE_TAC[GSYM zpowj];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(i:num) (k:num).
        real_of_int ((a:num->int) i) *
        sum {x | x < 2 * g}
         (\x. (r:num->real) x *
              real_of_int
               ((N:(((num+num)->num)->int)->num->num->int)
                ((t:num->((num+num)->num)->int) i) x k))`;
    `{i:num | i < n}`] sumj) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[e3j; IN_ELIM_THM] THEN X_GEN_TAC `y:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sum {i | i < n}
     (\i. real_of_int ((a:num->int) i) *
          sum {x | x < 2 * g}
           (\x. (r:num->real) x *
                real_of_int
                 ((N:(((num+num)->num)->int)->num->num->int)
                  ((t:num->((num+num)->num)->int) i) x y))) = &0`
  (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `x':num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * r * n:real = r * a * n`] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  REWRITE_TAC[GSYM int_mul_th; GSYM int_isum] THEN
  REMOVE_THEN "van" (MP_TAC o SPECL [`x':num`; `y:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO])
  (MATCH_MP REAL_TORUS_TATE_VECTORS_EXIST (CONJ pp img)))
  (MATCH_MP JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT
    (end_itlist CONJ [ac; alg; mnz]))))))
  (MATCH_MP JONE_COMPLEX_HECKE_REAL_TORUS
    (end_itlist CONJ [mnz; inj; mb]))))
  (MATCH_MP REGULAR_DIFFERENTIALS_X1_REAL_BASIS mnz)));;

remove_type_abbrev "mglp_lb";;
remove_type_abbrev "mglp_lc";;
the_interface := mg_lat_lindep_saved_interface;;
type_invention_error := mg_lat_lindep_saved_tie;;
