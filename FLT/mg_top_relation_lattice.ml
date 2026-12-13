(* ========================================================================= *)
(* The relations among the Hecke and diamond operators of J_1(M) hold at     *)
(* every weight two eigenform.                                               *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over Q, and t an *)
(* integer polynomial in the Hecke operators T_l and the diamond operators   *)
(* <l> at the primes l that do not divide M. If t kills J_1(M) over k, then  *)
(* t vanishes at the point (a_l(f), chi l) of every weight two eigenform f   *)
(* on Gamma_1(M) with character chi (HECKE_RELATION_JONE_EIGENFORM).         *)
(*                                                                           *)
(* The route. Over the complex numbers J_1(M) is a real torus C^n / L, on    *)
(* which the Hecke algebra acts by integer matrices N t on the lattice L and *)
(* by complex matrices Sm t on C^n; the Sm t are also the matrices of the    *)
(* Hecke algebra on a basis fj of the cusp forms of weight two on            *)
(* Gamma_1(M). The classes over k are the points of finite order of the      *)
(* torus, so an element t that kills J_1(M) over k has N t = 0 and           *)
(* Sm t = 0 (X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE_FAITHFUL). The          *)
(* coordinates v of an eigenform f in the basis fj are a common eigenvector  *)
(* of the matrices of the T_l and <l>, with the eigenvalues a_l(f) and       *)
(* chi l; so Sm t v is the value of t at these eigenvalues times v           *)
(* (COMPLEX_MATRICES_POLY_EIGENVECTOR, an induction over the polynomial),    *)
(* and v is not 0 since the first coefficient of f is 1.                     *)
(*                                                                           *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_top_relation_lattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefaith.ml";;
type_invention_error := false;;
needs "FLT/rds_integral.ml";;
type_invention_error := false;;
needs "FLT/complexsums.ml";;

let mg_top_relation_lattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The relations of J_1(M) at an eigenform.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integer polynomial in the T_l and <l> (l prime, not dividing M) that   *)
(* kills J_1(M) vanishes at (a_l(f), chi l) for every weight two eigenform f *)
(* on Gamma_1(M) with character chi. The matrix Sm t of t on a basis fj of   *)
(* the cusp forms is 0; the coordinates v of f are an eigenvector of the     *)
(* matrices of the T_l and <l>, so Sm t v is the value of t times v; and v   *)
(* is not 0, since the first coefficient of f is 1.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_RELATION_JONE_EIGENFORM = prove
 (`!(k:B ring) (h:real->B) (M:num) (chi:num->complex) (f:complex->complex)
   (t:((num+num)->num)->int).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     dirichlet_character M chi /\ gamma1_eigenform_with M 2 chi f /\
     hecke_diamond_inputs_all k h M /\
     t IN ring_carrier
           (poly_ring integer_ring
              ({INL l | prime l /\ ~(l divides M)} UNION
               {INR l | prime l /\ ~(l divides M)})) /\
     (!x. x IN group_carrier(jone k h M)
          ==> hecke_module_one_bar k h M t x = group_id(jone k h M))
     ==> poly_extend (integer_ring,complex_ring) (ring_of_int complex_ring)
           (\i. if ?l. i = INL l then qcoefficient (&1) f (OUTL i)
                else chi (OUTR i)) t =
         Cx(&0)`,
  let isl = prove
   (`(!l:num. (?m:num. (INL l:num+num) = INL m) <=> T) /\
     (!l:num. (?m:num. (INR l:num+num) = INL m) <=> F)`,
    REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6]) THEN
    LABEL_TAC "kill" (el 7 ths)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE_FAITHFUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `fj:num->complex->complex`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int` (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "ind" (el 1 cs) THEN LABEL_TAC "span" (el 2 cs) THEN
      LABEL_TAC "sc" (el 3 cs) THEN LABEL_TAC "sa" (el 4 cs) THEN
      LABEL_TAC "sm" (el 5 cs) THEN LABEL_TAC "hk" (el 6 cs) THEN
      LABEL_TAC "dm" (el 7 cs) THEN LABEL_TAC "fa" (el 13 cs))))))) THEN
  SUBGOAL_THEN `(t:((num+num)->num)->int) IN ring_carrier hecke_alg_one`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_alg_one] THEN MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC
     `{INL l | prime l /\ ~(l divides M)} UNION
      {INR l | prime l /\ ~(l divides M)}` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "fa" (MP_TAC o SPEC `t:((num+num)->num)->int`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "kill" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "zero" o CONJUNCT2)] THEN
  MP_TAC(SPECL [`M:num`; `2`; `chi:num->complex`; `f:complex->complex`]
    MF_BRIDGE_GAMMA1_EIGENFORM_WITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "eig") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  SUBGOAL_THEN `f IN modular_forms_character (&2) M chi` ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `&2:int`; `chi:num->complex`; `f:complex->complex`;
    `lam:num->complex`] HECKE_EIGENFORM_LEVEL_QCOEFFICIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "eig" (fun th -> ASM_SIMP_TAC[th]);
    DISCH_THEN(LABEL_TAC "lamq" o CONJUNCT1)] THEN
  USE_THEN "span" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `v:num->complex` (LABEL_TAC "co"))] THEN
  SUBGOAL_THEN
   `!x i. x IN {INL l | prime l /\ ~(l divides M)} UNION
               {INR l | prime l /\ ~(l divides M)} /\ i < n
          ==> vsum {j | j < n}
                   (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                          (poly_var integer_ring x) i j * v j) =
              (if ?l. x =
               INL l then qcoefficient (&1) (f:complex->complex) (OUTL x)
               else (chi:num->complex) (OUTR x)) * v i`
  (LABEL_TAC "var") THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `x:num+num` THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `l:num`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    REWRITE_TAC[isl; OUTL; OUTR; GSYM hecke_gen_one; GSYM diamond_gen] THEN
    MATCH_MP_TAC VSUM_COMPLEX_COORDINATES_EIGENVECTOR THEN
    MAP_EVERY EXISTS_TAC [`upper_halfplane`; `fj:num->complex->complex`] THEN
    (CONJ_TAC THENL [USE_THEN "ind" ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "co" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `z IN upper_halfplane`))]) THENL
     [TRANS_TAC EQ_TRANS `hecke_operator_level M l (&2) f z` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`M:num`; `l:num`; `&2:int`; `{j:num | j < n}`; `v:num->complex`;
          `fj:num->complex->complex`; `f:complex->complex`; `z:complex`]
         HECKE_OPERATOR_LEVEL_LINEAR_COMBINATION) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; PRIME_IMP_NZ];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN USE_THEN "hk" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[PRIME_IMP_NZ]];
      TRANS_TAC EQ_TRANS `diamond_operator M (&2) l f z` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`M:num`; `&2:int`; `l:num`; `{j:num | j < n}`; `v:num->complex`;
          `fj:num->complex->complex`; `f:complex->complex`; `z:complex`]
         DIAMOND_OPERATOR_LINEAR_COMBINATION) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN USE_THEN "dm" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `{INL l | prime l} UNION IMAGE INR (:num)`;
    `Sm:(((num+num)->num)->int)->num->num->complex`;
    `{INL l | prime l /\ ~(l divides M)} UNION
     {INR l | prime l /\ ~(l divides M)}`;
    `\i:num+num. if ?l. i = INL l then qcoefficient (&1) (f:complex->complex)
                                              (OUTL i)
                 else (chi:num->complex) (OUTR i)`;
    `v:num->complex`] COMPLEX_MATRICES_POLY_EIGENVECTOR) THEN
  REWRITE_TAC[GSYM hecke_alg_one] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      USE_THEN "sc" ACCEPT_TAC;
      USE_THEN "sa" ACCEPT_TAC;
      USE_THEN "sm" ACCEPT_TAC;
      USE_THEN "var" ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPEC `t:((num+num)->num)->int`)] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "val")] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (v:num->complex) i = Cx(&0)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "val" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    SUBGOAL_THEN
     `vsum {j | j < n}
           (\j. (Sm:(((num+num)->num)->int)->num->num->complex) t i j *
                (v:num->complex) j) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "zero" (fun th ->
        ASM_SIMP_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);
      ASM_SMT_TAC[COMPLEX_ENTIRE]];
    ALL_TAC] THEN
  UNDISCH_TAC `qcoefficient (&1) (f:complex->complex) 1 = Cx(&1)` THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (f:complex->complex) =
    qcoefficient (&1) (\z:complex. Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "co" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]);;

the_interface := mg_top_relation_lattice_saved_interface;;
type_invention_error := mg_top_relation_lattice_saved_tie;;
