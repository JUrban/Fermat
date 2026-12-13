(* ========================================================================= *)
(* THE EISENSTEIN LAW AT THE PRIME p THAT DIVIDES THE LEVEL ONCE: FOR A      *)
(* CLASS y OF J_0(N p) FIXED BY THE INERTIA GROUP AT p AND A PRIME l NOT     *)
(* DIVIDING N p, THE CLASS T_l y - (l + 1) y IS GOOD.                        *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml) the           *)
(* classes of J_0(N q) fixed by the inertia group at q have a component in   *)
(* the component group of the widths of the crossings; the component map is  *)
(* a homomorphism on them and its kernel is the set of the good classes      *)
(* (CURVE_COVER_COMPONENT_HOMOMORPHISM of FLT/mg_cover_comp.ml at the        *)
(* pairs of the inertia group). The Hecke operator of a prime l not dividing *)
(* N q multiplies the component by l + 1 (X0NQ_COMP_HECKE of                 *)
(* FLT/mg_x0inst_comphecke.ml), and the Hecke algebra commutes with the      *)
(* automorphisms of the field of constants                                   *)
(* (SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR of                  *)
(* FLT/jzerohecke.ml). So for a fixed class y the class                      *)
(* (T_l - (l + 1)) y = T_l y / y^(l + 1) is fixed and has the trivial        *)
(* component: it is good. Here:                                              *)
(*  - X0NQ_COMP_FIXED_KERNEL: the component map of the setting on the fixed  *)
(*    classes is a homomorphism with the good classes as its kernel;         *)
(*  - X0NQ_HECKE_EISENSTEIN_GOOD: the law in the setting;                    *)
(*  - MG_IP_S5_EIS: the law at the chosen instance of the covering of        *)
(*    X_0(N p) at a place over an odd prime p: the class lies in             *)
(*    mg_ip_fin k h N p (v,m) 0 (the setting at the residue field on the     *)
(*    cosets of m has the good classes of the chosen instance:               *)
(*    MG_IP_PARTS_EXPLICIT of FLT/mg_ip_indep.ml).                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_s5_eis_saved_tie = !type_invention_error;;
(* The needs lines: FLT/mg_ip_exists.ml first (every file is then read       *)
(* as in a first load of that file), then the covering vocabulary.           *)
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_comphecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_pull.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := true;;

let mg_ip_s5_eis_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE SETTING.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component map on the classes fixed by the inertia group: a            *)
(* homomorphism into the component group, with the good classes as its       *)
(* kernel (CURVE_COVER_COMPONENT_HOMOMORPHISM for the pairs of the inertia   *)
(* group: they are inertial maps of the covering, a fixed class has a fixed  *)
(* divisor, and the parameters of the annuli are fixed).                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COMP_FIXED_KERNEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> group_homomorphism
          (subgroup_generated (jzero k0 hq (N * q))
             {x | x IN group_carrier (jzero k0 hq (N * q)) /\
                  !sg. sg IN group_carrier
                              (inertia_group (rational_field,k0) hq
                                 (subring_generated k0 v) m)
                       ==> IMAGE (frag_extend
                             (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                             x = x},
           FST (character_component_group {e | e < mm} wd))
          (curve_cover_component
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) (v,abv,ring_of_num k0 q)
             (x0_function_field k N,laurent_const k o red)
             ({U | curve_place
                     (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) U /\
                   place_spec_strict_snd k k0 hq N q sp U} UNION
              x0nq_fixed_dom_snd k k0 hq N q v red sp
                (ss_places q N k),
              place_spec_reduce_snd k0 hq N q sp)
             mm (adom,t1,wd)) /\
        (!x. x IN group_carrier (jzero k0 hq (N * q)) /\
             (!sg. sg IN group_carrier
                         (inertia_group (rational_field,k0) hq
                            (subring_generated k0 v) m)
                   ==> IMAGE (frag_extend
                         (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                         x = x)
             ==> (curve_cover_component
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) (v,abv,ring_of_num k0 q)
                    (x0_function_field k N,laurent_const k o red)
                    ({U | curve_place
                            (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) U /\
                          place_spec_strict_snd k k0 hq N q sp U} UNION
                     x0nq_fixed_dom_snd k k0 hq N q v red sp
                       (ss_places q N k),
                     place_spec_reduce_snd k0 hq N q sp)
                    mm (adom,t1,wd) x =
                  group_id
                    (FST (character_component_group {e | e < mm} wd)) <=>
                  x0nq_cover_good k k0 hq N q v red sp x))`,
  let ch = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b /\ c /\ d ==> e) ==> a ==> b /\ c /\ d ==> e`)
    (SPEC_ALL CURVE_COVER_COMPONENT_HOMOMORPHISM))
  and op = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b ==> d) ==> a ==> b ==> d`)
    (SPEC_ALL CURVE_COVER_ORBITS_OF_PARAMETERS))
  and igt =
   `{(laurent_coeffmap (k0:B ring,k0) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)}` in
  let (inert_tac:tactic) =
    REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "cov" (fun cov -> MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m";
      Xv "red"; Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red";
      Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2";
      Xv "mm"; Xv "adom"; Xv "xs"; Xt(rand(rand(concl cov))); Xv "sg"]
     X0NQ_INERTIA_AUTOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_cover_good; jzero] THEN
  USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP ch cov))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [inert_tac; ALL_TAC] THEN
    CONJ_TAC THENL
     [(* a class fixed by the pairs has a divisor fixed by them *)
      GEN_TAC THEN STRIP_TAC THEN
      MG_X8_SPECL_TAC
       [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "x"]
       X0NQ_INERTIA_DESCENT THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      (* the logarithmic sums of the divisors fixed by the pairs *)
      USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP op cov))) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REPEAT CONJ_TAC THENL
       [inert_tac;
        MG_X8_SPECL_TAC
         [Xv "k"; Xv "k0"; Xv "hq"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
         X0NQ_INERTIA_BASE THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "inf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hm") (LABEL_TAC "kr")) THEN
  CONJ_TAC THENL [USE_THEN "hm" ACCEPT_TAC; USE_THEN "kr" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a prime l not dividing N q and a class y of J_0(N q) fixed by the     *)
(* inertia group at q, the class (T_l - (l + 1)) y is good: it is the        *)
(* quotient of T_l y by y^(l + 1), both fixed by the inertia group, and      *)
(* their components agree.                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_HECKE_EISENSTEIN_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs /\
    hecke_operators_commute_bar k0 hq (N * q)
    ==> !l y. prime l /\ ~(l divides N * q) /\
              y IN group_carrier (jzero k0 hq (N * q)) /\
              (!sg. sg IN group_carrier
                      (inertia_group (rational_field,k0) hq
                         (subring_generated k0 v) m)
                    ==> IMAGE (frag_extend
                          (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                          y = y)
              ==> x0nq_cover_good k k0 hq N q v red sp
                    (hecke_module_bar k0 hq (N * q)
                       (ring_sub hecke_alg (hecke_gen l)
                          (poly_const integer_ring (&l + &1:int))) y)`,
  let inert_gal = REWRITE_RULE[SUBSET] (prove
   (`!(k:A ring) (l:B ring) (h:A->B) b Q.
        group_carrier(inertia_group (k,l) h b Q) SUBSET
        group_carrier(galois_group (k,l) h)`,
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]))
  and eis_const = prove
   (`!l. poly_const integer_ring (&l + &1:int) =
         ring_of_num hecke_alg (l + 1)`,
    REWRITE_TAC[hecke_alg; RING_OF_NUM_POLY_RING; INTEGER_RING_OF_NUM;
                GSYM INT_OF_NUM_ADD]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "hc")) THEN
  MAP_EVERY X_GEN_TAC
   [`l:num`;
    `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "ln") (CONJUNCTS_THEN2 (LABEL_TAC "yj") (LABEL_TAC "yf")))) THEN
  USE_THEN "set" (fun s ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [x0nq_join_setting] s) in
    LABEL_TAC "fk0" (el 0 c) THEN LABEL_TAC "alg" (el 2 c)) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (fun th -> SMT_TAC
     [th; algebraic_extension; field_extension; ring_monomorphism]);
    ALL_TAC] THEN
  (* J_0(N q) as a module over the Hecke algebra, and the two scalars *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULE_HECKE_MODULE_BAR) THEN
  USE_THEN "fk0" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "md") THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` (LABEL_TAC "gl") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub hecke_alg (hecke_gen l)
      (poly_const integer_ring (&l + &1:int)) IN ring_carrier hecke_alg`
  (LABEL_TAC "tt") THENL
   [MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; POLY_CONST; IN_ELIM_THM;
                INTEGER_RING; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (T_l - (l + 1)) y is the quotient of T_l y by y^(l + 1) *)
  SUBGOAL_THEN
   `hecke_module_bar k0 (hq:real->B) (N * q)
      (ring_sub hecke_alg (hecke_gen l)
         (poly_const integer_ring (&l + &1:int)))
      (y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    group_div (jzero k0 hq (N * q))
      (hecke_module_bar k0 hq (N * q) (hecke_gen l) y)
      (group_pow (jzero k0 hq (N * q)) y (l + 1))`
  (LABEL_TAC "zeq") THENL
   [REWRITE_TAC[eis_const] THEN
    USE_THEN "md" (fun md ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL md;
                   MATCH_MP MODULE_OF_NUM_SMUL md; RING_OF_NUM]);
    ALL_TAC] THEN
  (* the Hecke algebra maps y to classes fixed by the inertia group *)
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> !sg. sg IN group_carrier
                        (inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)
                 ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                       (hecke_module_bar k0 hq (N * q) t
                         (y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag
                            ->bool)) =
                     hecke_module_bar k0 hq (N * q) t y`
  (LABEL_TAC "fx") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`; `t:(num->num)->int`;
      `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP inert_gal);
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      USE_THEN "yf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the component map on the fixed classes, and its kernel *)
  USE_THEN "set" (fun s ->
    let args = snd(strip_comb(concl s)) in
    let th = MP (SPECL args X0NQ_COMP_FIXED_KERNEL) s in
    LABEL_TAC "hm" (CONJUNCT1 th) THEN LABEL_TAC "kr" (CONJUNCT2 th)) THEN
  (* the component of T_l y is the (l + 1)-th power of the component of y *)
  USE_THEN "set" (fun s -> USE_THEN "hc" (fun c ->
   USE_THEN "pl" (fun a -> USE_THEN "ln" (fun b ->
    USE_THEN "yj" (fun d -> USE_THEN "yf" (fun e ->
     let args = snd(strip_comb(concl s)) in
     LABEL_TAC "h3" (MATCH_MP (MP (SPECL args X0NQ_COMP_HECKE) (CONJ s c))
                              (end_itlist CONJ [a; b; d; e])))))))) THEN
  (* a fixed class lies in the subgroup of the fixed classes *)
  SUBGOAL_THEN
   `!x. x IN group_carrier (jzero k0 (hq:real->B) (N * q)) /\
        (!sg. sg IN group_carrier
                      (inertia_group (rational_field,k0) hq
                         (subring_generated k0 v) m)
              ==> IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                    x = x)
        ==> x IN group_carrier
              (subgroup_generated (jzero k0 hq (N * q))
                {x | x IN group_carrier (jzero k0 hq (N * q)) /\
                     !sg. sg IN group_carrier
                                 (inertia_group (rational_field,k0) hq
                                    (subring_generated k0 v) m)
                          ==> IMAGE (frag_extend
                                (frag_of o
                                 IMAGE (laurent_coeffmap (k0,k0) sg)))
                                x = x})`
  (LABEL_TAC "inc") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* it is enough that the component of (T_l - (l + 1)) y is trivial *)
  W(fun (_,w) -> USE_THEN "kr" (MP_TAC o SPEC (rand w))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
      CONJ_TAC THENL [USE_THEN "tt" ACCEPT_TAC; USE_THEN "yj" ACCEPT_TAC];
      USE_THEN "fx" (fun fx -> USE_THEN "tt" (fun tt ->
        ACCEPT_TAC(MATCH_MP fx tt)))];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "zeq" SUBST1_TAC THEN
  USE_THEN "hm" (fun hm -> USE_THEN "inc" (fun inc ->
   USE_THEN "md" (fun md -> USE_THEN "gl" (fun gl ->
    USE_THEN "yj" (fun yj -> USE_THEN "yf" (fun yf ->
     USE_THEN "fx" (fun fx -> USE_THEN "h3" (fun h3 ->
      let yh = MATCH_MP inc (CONJ yj yf) in
      let uj = MATCH_MP (MATCH_MP MODULE_SMUL md) (CONJ gl yj) in
      let uh = MATCH_MP inc (CONJ uj (MATCH_MP fx gl)) in
      let wh = REWRITE_RULE[GROUP_POW_SUBGROUP_GENERATED]
                (SPEC `l + 1` (MATCH_MP GROUP_POW yh)) in
      let dv = REWRITE_RULE[GROUP_DIV_SUBGROUP_GENERATED]
                (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV hm)
                          (CONJ uh wh)) in
      let pw = REWRITE_RULE[GROUP_POW_SUBGROUP_GENERATED]
                (SPEC `l + 1`
                  (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hm) yh)) in
      SUBST1_TAC dv THEN SUBST1_TAC pw THEN SUBST1_TAC h3 THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] hm)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ACCEPT_TAC yh)))))))));;

(* ========================================================================= *)
(* THE CHOSEN INSTANCE AT A PLACE OVER AN ODD PRIME p.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a class y of J_0(N p) that the inertia group at p fixes and a prime l *)
(* not dividing N p, T_l y - (l + 1) y lies in the finite part at 0, that    *)
(* is, it is a good class of the chosen instance: the setting at the residue *)
(* field on the cosets of m has the good classes of the chosen instance      *)
(* (MG_IP_PARTS_EXPLICIT).                                                   *)
(* ------------------------------------------------------------------------- *)

let MG_IP_S5_EIS = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    (!l. prime l ==> hecke_inputs_along k h (N * p) l) /\
    hecke_operators_commute_bar k h (N * p)
    ==> !l y. prime l /\ ~(l divides N * p) /\
              y IN group_carrier(jzero k h (N * p)) /\
              (!sg. sg IN group_carrier
                           (inertia_group (rational_field,k) h
                              (subring_generated k v) m)
                    ==> IMAGE (frag_extend (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) y = y)
              ==> hecke_module_bar k h (N * p)
                   (ring_sub hecke_alg (hecke_gen l)
                      (poly_const integer_ring (&l + &1:int))) y IN
                  mg_ip_fin k h N p (v,m) 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "alg" (el 1 c) THEN LABEL_TAC "cm" (el 8 c) THEN
    LABEL_TAC "inst" (MATCH_MP MG_IP_INSTANCE_EXISTS
     (end_itlist CONJ
       [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c; el 6 c])) THEN
    LABEL_TAC "base" (MATCH_MP MG_IP_SETTING
     (end_itlist CONJ [el 0 c; el 1 c; el 2 c; el 3 c; el 5 c; el 6 c]))) THEN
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
  USE_THEN "alg" (fun a -> USE_THEN "inst" (fun b ->
   USE_THEN "pt" (fun c -> USE_THEN "cov" (fun d ->
    MP_TAC(MATCH_MP (mg_ip_inst_first 4 MG_IP_PARTS_EXPLICIT [a; b; c; d])
                    (end_itlist CONJ [a; b; c; d])))))) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 2 (CONJUNCTS th); IN_CURVE_COVER_FIN; GSYM jzero]) THEN
  (* the law of the setting, instantiated by its arguments (the types are    *)
  (* instantiated)                                                           *)
  USE_THEN "set" (fun s -> USE_THEN "cm" (fun c ->
    let args = snd(strip_comb(concl s)) in
    LABEL_TAC "eis" (REWRITE_RULE[x0nq_cover_good]
      (MP (ISPECL args X0NQ_HECKE_EISENSTEIN_GOOD) (CONJ s c))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULE_HECKE_MODULE_BAR) THEN
  USE_THEN "base" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(LABEL_TAC "md") THEN
  MAP_EVERY X_GEN_TAC
   [`l:num`;
    `y:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "pl nd yc yf" THEN
  SUBGOAL_THEN
   `ring_sub hecke_alg (hecke_gen l)
      (poly_const integer_ring (&l + &1:int)) IN ring_carrier hecke_alg`
  (LABEL_TAC "tt") THENL
   [MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; POLY_CONST; IN_ELIM_THM;
                INTEGER_RING; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_pow];
    USE_THEN "eis" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_s5_eis_saved_interface;;
type_invention_error := mg_ip_s5_eis_saved_tie;;
