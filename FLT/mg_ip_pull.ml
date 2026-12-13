(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE PULL BACKS OF THE CLASSES OF *)
(* J_0(N) ALONG THE TWO DEGENERACY MAPS LIE IN THE FINITE PART OF J_0(N p).  *)
(*                                                                           *)
(* k0 is algebraically closed and algebraic over the rationals through hq,   *)
(* q a prime not dividing the level N, (v,m) a place of k0 over q. The two   *)
(* degeneracy maps embed the function field of X_0(N) over k0 into that of   *)
(* X_0(N q): the inclusion I and the substitution laurent_qexpand k0 q.      *)
(*  - MODULAR_FUNCTION_FIELD_BAR_INCLUSION_DEGREE: the inclusion has the     *)
(*    degree q + 1 (the degree of the substitution, FINRANK_ALONG_HECKE_     *)
(*    BETA_BAR, carried over by an Atkin-Lehner automorphism of the level    *)
(*    N q, which exchanges the two maps).                                    *)
(*  - X0NQ_JOIN_SETTING_AT: for EVERY residue field (k,red) of v the data    *)
(*    x0nq_join_setting of FLT/mg_x0inst_setting.ml exist (the covering      *)
(*    of X_0(N q) by two charts and the covering of X_0(N) by one chart at   *)
(*    one place map); X0NQ_JOIN_SETTING_EXISTS has them for some residue     *)
(*    field.                                                                 *)
(*  - X0NQ_PULLBACK_GOOD: in that setting the pull back of every class of    *)
(*    J_0(N) along the substitution, and along the inclusion, is a good      *)
(*    class of J_0(N q): the pull back law of FLT/mg_cover_one_pull.ml       *)
(*    (CURVE_COVER_CHART_PULLBACK_GOOD_PAIR) with the four morphisms of      *)
(*    charts X0N_DEGENERACY_CHART_MORPHISMS; on the residue curve the two    *)
(*    maps are the identity and the substitution q -> q^q, of the degrees 1  *)
(*    and q, and 1 + q is the degree of each degeneracy map.                 *)
(*  - MG_IP_PULLBACK_FIN: if an instance mg_ip_instance exists at a place    *)
(*    over p, both pull backs of every class of J_0(N) lie in                *)
(*    mg_ip_fin k h N p (v,m) 0, the good classes of the chosen instance:    *)
(*    the setting at the residue field of the place has the charts of a      *)
(*    prolongation tuple, so that its good classes are those of the chosen   *)
(*    instance (MG_IP_PARTS_EXPLICIT of FLT/mg_ip_indep.ml).                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_pull_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_atq.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_fin.ml";;
(* the files that the next line still reads are read with real on top,   *)
(* then complex, num, int: as in a first load of that file               *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_atq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_ip_pull_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE DEGREE OF THE INCLUSION.                                              *)
(* ========================================================================= *)

let MODULAR_FUNCTION_FIELD_BAR_INCLUSION_DEGREE = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> extension_degree
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q)) I = q + 1`,
  let he = prove
   (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
    REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `s:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
    EXISTS_ALG_EQUIV_COMP_HECKE_ALPHA_BAR_EQ_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; he; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "tg")
     (CONJUNCTS_THEN2 (LABEL_TAC "tab") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`
  (LABEL_TAC "ti") THENL
   [USE_THEN "tg" MP_TAC THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    JZERO_HECKE_PRIME_IDENTITIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    FINRANK_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; he] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`I:((((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `t:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) = 1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  REWRITE_TAC[o_THM; I_THM] THEN USE_THEN "tab" ACCEPT_TAC);;

(* ========================================================================= *)
(* THE SETTING AT A GIVEN RESIDUE FIELD.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a valuation ring (v,m) over q of an algebraic closure of the          *)
(* rationals, a level N prime to q and EVERY residue field (k,red) of v      *)
(* there are data of the reduction of X_0(N q) and X_0(N) at q (an absolute  *)
(* value with unit ball v: QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE; then     *)
(* X0NQ_COVERING_PARAMETERS_ONE_SP and X0NQ_COVERING_ONE_AT).                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_JOIN_SETTING_AT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A).
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v)))
        ==> ?abv sp sppic redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
              x0nq_join_setting k k0 hq N q v m red abv sp sppic
                redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set0") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`] QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ANTS_TAC THENL [USE_THEN "set0" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `abv:B->real` (LABEL_TAC "av")) THEN
  USE_THEN "set0" (fun a -> USE_THEN "av" (fun b ->
    LABEL_TAC "set" (end_itlist CONJ (CONJUNCTS a @ CONJUNCTS b)))) THEN
  (* the covering by two charts at a place map with the two laws *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"] X0NQ_COVERING_PARAMETERS_ONE_SP THEN
  ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "cov")) THEN
  (* the covering by one chart at the same place map *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"] X0NQ_COVERING_ONE_AT THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "one")] THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC (map (mg_x8_term gl)
     [Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
      Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
      Xv "qe"; Xv "wd"; Xv "xs"])) THEN
  REWRITE_TAC[x0nq_join_setting] THEN
  REPEAT CONJ_TAC THEN
  FIRST [USE_THEN "one" ACCEPT_TAC;
         USE_THEN "set" (fun th -> FIRST (map ACCEPT_TAC (CONJUNCTS th)));
         USE_THEN "cov" (fun th -> FIRST (map ACCEPT_TAC (CONJUNCTS th)))]);;

(* ========================================================================= *)
(* THE PULL BACKS ARE GOOD: IN THE SETTING.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For every class y of J_0(N) the class of the pull back of a divisor of y  *)
(* along the substitution q -> q^q, and along the inclusion, is good for the *)
(* covering of the setting. (The local lemma mfb is MODULAR_FUNCTION_FIELD_  *)
(* BAR_FIELD_EXTENSION of FLT/jzerocusp.ml with its proof: that file is      *)
(* not among the files read here.)                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_PULLBACK_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic redbar
   iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1 w2
          r2 mm adom t1 t2 qe wd xs
        ==> !y. y IN group_carrier(jzero k0 hq N)
                ==> x0nq_cover_good k k0 hq N q v red sp
                     (right_coset
                       (free_abelian_group
                         {P | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) P})
                       (curve_principal_divisors
                         (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) INTER
                        {c | curve_divisor_degree
                              (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) c = &0})
                       (curve_divisor_pullback
                         (k0,modular_function_field_bar k0 hq N,
                          modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) (laurent_qexpand k0 q)
                         (@d. d IN y))) /\
                    x0nq_cover_good k k0 hq N q v red sp
                     (right_coset
                       (free_abelian_group
                         {P | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) P})
                       (curve_principal_divisors
                         (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) INTER
                        {c | curve_divisor_degree
                              (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) c = &0})
                       (curve_divisor_pullback
                         (k0,modular_function_field_bar k0 hq N,
                          modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) I (@d. d IN y)))`,
  let he = prove
   (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
    REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM])
  and mfb = prove
   (`!(k:B ring) (h:real->B) n.
        field k
        ==> field_extension (k,modular_function_field_bar k h n)
                            (laurent_const k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    REWRITE_TAC[field_extension; modular_function_field_bar;
                laurent_base_change] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
      REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!c:B. c IN ring_carrier k
              ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
       (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_SIMP_TAC[]])
  and gp =
    let avs = fst(strip_forall(concl CURVE_COVER_CHART_PULLBACK_GOOD_PAIR)) in
    GENL avs (MATCH_MP
      (TAUT `(a /\ b /\ c ==> d) ==> a /\ b ==> c ==> d`)
      (SPECL avs CURVE_COVER_CHART_PULLBACK_GOOD_PAIR)) in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hh") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  (* the four morphisms of the charts *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar"; Xv "iota";
    Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"]
   X0N_DEGENERACY_CHART_MORPHISMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[he] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm1") (CONJUNCTS_THEN2
   (LABEL_TAC "cm2") (CONJUNCTS_THEN2 (LABEL_TAC "cm3")
     (LABEL_TAC "cm4")))) THEN
  (* the identities over the base *)
  MG_X8_SPECL_TAC [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"]
    JZERO_HECKE_PRIME_IDENTITIES THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fbe") (CONJUNCTS_THEN2
   (LABEL_TAC "fal") (CONJUNCTS_THEN2 (LABEL_TAC "ibe") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    FINRANK_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; he] THEN
  DISCH_THEN(LABEL_TAC "dbe") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_INCLUSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "dal" o ONCE_REWRITE_RULE[ADD_SYM]) THEN
  (* the inclusion is separable: characteristic 0 *)
  SUBGOAL_THEN
   `curve_fundamental_identity
     (k0:B ring,modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * q)) (laurent_const k0) I`
  (LABEL_TAC "ial") THENL
   [MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_SIMP_TAC[mfb] THEN
    MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    SUBGOAL_THEN
     `ring_char(modular_function_field_bar (k0:B ring) hq N) = 0`
     (fun th -> SIMP_TAC[th; PERFECT_FIELD_CHAR_0]) THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] mfb) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
      USE_THEN "alg" (SUBST1_TAC o SYM o
        MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o
        MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[LAURENT_FIELD]];
    ALL_TAC] THEN
  (* the identities on the residue curve *)
  USE_THEN "cov" (fun cov ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov) in
    LABEL_TAC "fl" (el 1 fs) THEN LABEL_TAC "ffb" (el 7 fs) THEN
    LABEL_TAC "fekb" (el 8 fs) THEN LABEL_TAC "ckb" (el 10 fs)) THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field (k:A ring) N,x0_function_field k N) I
     /\
    separable_extension (x0_function_field k N,x0_function_field k N) I /\
    extension_degree (x0_function_field k N,x0_function_field k N) I = 1`
  (CONJUNCTS_THEN2 (LABEL_TAC "fI") (CONJUNCTS_THEN2 (LABEL_TAC "sI")
    (LABEL_TAC "dI"))) THENL
   [ASM_SIMP_TAC[SEPARABLE_EXTENSION_REFL; EXTENSION_DEGREE_REFL] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    ALL_TAC] THEN
  USE_THEN "fekb" (fun fe -> USE_THEN "fI" (fun fI -> USE_THEN "sI" (fun sI ->
    LABEL_TAC "iI" (MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
      (CONJ fe (CONJ fI sI)))))) THEN
  USE_THEN "fekb" (fun th ->
    let i = rand(concl th)
    and kb = fst(dest_pair(rand(rator(concl th)))) in
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; kb; i]
      X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS_BASE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I; IMAGE_o]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fq") (CONJUNCTS_THEN2
   (LABEL_TAC "dq") (CONJUNCTS_THEN2 (LABEL_TAC "iq") (K ALL_TAC)))) THEN
  (* the pull back law, for the substitution and for the inclusion *)
  USE_THEN "cov" (fun cov -> USE_THEN "one" (fun one ->
    LABEL_TAC "gp" (MATCH_MP gp (CONJ cov one)))) THEN
  USE_THEN "gp" (fun g -> USE_THEN "cm4" (fun c4 -> USE_THEN "cm2" (fun c2 ->
    let be,ps1 = dest_pair(rand(concl c4))
    and ps2 = snd(dest_pair(rand(concl c2))) in
    MP_TAC(SPECL [be; ps1; ps2] g)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[I_THM; LAURENT_QEXPAND_CONST];
    DISCH_THEN(LABEL_TAC "gb")] THEN
  USE_THEN "gp" (fun g -> USE_THEN "cm1" (fun c1 -> USE_THEN "cm3" (fun c3 ->
    let al,ph1 = dest_pair(rand(concl c1))
    and ph2 = snd(dest_pair(rand(concl c3))) in
    MP_TAC(SPECL [al; ph1; ph2] g)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[I_THM; LAURENT_QEXPAND_CONST];
    DISCH_THEN(LABEL_TAC "ga")] THEN
  REWRITE_TAC[x0nq_cover_good; jzero] THEN GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "gb" (fun th ->
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP th));
    USE_THEN "ga" (fun th ->
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP th))]);;

(* ========================================================================= *)
(* THE PULL BACKS LIE IN THE FINITE PART OF THE CHOSEN INSTANCE.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If an instance exists at the place (v,m) over p: for every class y of     *)
(* J_0(N) the classes of the two pull backs of a divisor of y lie in the     *)
(* finite part mg_ip_fin k h N p (v,m) 0 (the good classes of the chosen     *)
(* instance).                                                                *)
(* ------------------------------------------------------------------------- *)

let MG_IP_PULLBACK_FIN = prove
 (`!(k:A ring) (h:real->A) N p v m y.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d) /\
        y IN group_carrier(jzero k h N)
        ==> right_coset
             (free_abelian_group
               {P | curve_place (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) P})
             (curve_principal_divisors
               (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              INTER
              {c | curve_divisor_degree
                    (k,modular_function_field_bar k h (N * p))
                    (laurent_const k) c = &0})
             (curve_divisor_pullback
               (k,modular_function_field_bar k h N,
                modular_function_field_bar k h (N * p))
               (laurent_const k) (laurent_qexpand k p) (@d. d IN y)) IN
            mg_ip_fin k h N p (v,m) 0 /\
            right_coset
             (free_abelian_group
               {P | curve_place (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) P})
             (curve_principal_divisors
               (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              INTER
              {c | curve_divisor_degree
                    (k,modular_function_field_bar k h (N * p))
                    (laurent_const k) c = &0})
             (curve_divisor_pullback
               (k,modular_function_field_bar k h N,
                modular_function_field_bar k h (N * p))
               (laurent_const k) I (@d. d IN y)) IN
            mg_ip_fin k h N p (v,m) 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "alg" (el 1 c) THEN LABEL_TAC "inst" (el 6 c) THEN
    LABEL_TAC "yy" (el 7 c) THEN
    LABEL_TAC "base" (MATCH_MP MG_IP_SETTING
     (end_itlist CONJ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c]))) THEN
  (* the setting at the residue field on the cosets of m *)
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`; `k:A ring`;
    `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
    `ring_coset (subring_generated (k:A ring) v) m`]
   X0NQ_JOIN_SETTING_AT) THEN
  ANTS_TAC THENL
   [FIRST [USE_THEN "base" ACCEPT_TAC;
           USE_THEN "base" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [x0nq_join_setting] th) in
    LABEL_TAC "pt" (el 16 c) THEN LABEL_TAC "cov" (el 17 c)) THEN
  (* the finite part of the chosen instance is that of the setting *)
  USE_THEN "alg" (fun a -> USE_THEN "inst" (fun b ->
   USE_THEN "pt" (fun c -> USE_THEN "cov" (fun d ->
    MP_TAC(MATCH_MP (mg_ip_inst_first 4 MG_IP_PARTS_EXPLICIT [a; b; c; d])
                    (end_itlist CONJ [a; b; c; d])))))) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 2 (CONJUNCTS th); IN_CURVE_COVER_FIN;
                CONJUNCT1 group_pow]) THEN
  (* both pull backs are good in the setting *)
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_PULLBACK_GOOD) THEN
  DISCH_THEN(fun th -> USE_THEN "yy" (MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[x0nq_cover_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gb") (LABEL_TAC "ga")) THEN
  USE_THEN "cov" (fun cov ->
    let inp = MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov in
    USE_THEN "gb" (fun gb -> USE_THEN "ga" (fun ga ->
      REWRITE_TAC[gb; ga; MATCH_MP inp gb; MATCH_MP inp ga]))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_pull_saved_interface;;
type_invention_error := mg_ip_pull_saved_tie;;
