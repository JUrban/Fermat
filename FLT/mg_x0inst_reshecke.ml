(* ========================================================================= *)
(* THE HECKE MODULE ON Pic0 OF THE RESIDUE CURVE OF X_0(N) AT A PRIME q NOT  *)
(* DIVIDING N.                                                               *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - CURVE_DIVISOR_PULLBACK_BASE: the pull back of a divisor of degree 0    *)
(*    along a finite embedding with the fundamental identity is a divisor of *)
(*    degree 0 (with the base map of the upper field named).                 *)
(*  - MODULE_EPIMORPHISM_TRANSPORT: a module structure passes to the image   *)
(*    of a group epimorphism whose kernel the scalars keep, and the          *)
(*    epimorphism is then equivariant.                                       *)
(*  - HECKE_ALPHA_BETA_BAR: the two degeneracy maps between the function     *)
(*    fields of the levels n and n l as functions: the inclusion and the     *)
(*    substitution q -> q^l.                                                 *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* SP0 the specialization of the covering of X_0(N) by one chart:            *)
(*  - X0NQ_CHART_SP_EPIMORPHISM: SP0 maps J_0(N) onto Pic0 of the residue    *)
(*    curve.                                                                 *)
(*  - X0NQ_ATQ_DEGENERACY_TAC: the two degeneracy maps of the level N q      *)
(*    over the level N as morphisms of the charts, with the identities over  *)
(*    the base and on the residue curve (the inputs of the push forward and  *)
(*    of the pull back law of the coverings).                                *)
(*  - X0NQ_CHART_SP_HECKE_ATQ: hecke_gen q keeps the kernel of SP0. The      *)
(*    operator at q of the level N is "pull back along the substitution of   *)
(*    q^q for q, push forward along the inclusion" through J_0(N q); the     *)
(*    pull back of a class y is good with the pair of the two pull backs of  *)
(*    SP0 y on the residue curve (CURVE_COVER_CHART_PULLBACK_GOOD_PAIR), and *)
(*    SP0 of the push forward of a good class is the product of the two      *)
(*    push forwards of its pair (CURVE_COVER_CHART_PUSHFORWARD_SP_PAIR): the *)
(*    congruence relation on the residue curve; all four maps of classes are *)
(*    homomorphisms.                                                         *)
(*  - X0NQ_RES_HECKE_KERNEL: hecke_gen l keeps the kernel of SP0 for every   *)
(*    prime l (at l other than q: X0NQ_CHART_SP_HECKE_PRIME).                *)
(*  - X0NQ_RES_HECKE_MODULE: there is a module structure ep of the Hecke     *)
(*    algebra on Pic0 of the residue curve with SP0 (t y) = ep t (SP0 y)     *)
(*    for every t of the Hecke algebra and every class y of J_0(N).          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_reshecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssrows.ml";;
type_invention_error := true;;

let mg_x0inst_reshecke_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pull back of a divisor of degree 0 is a divisor of degree 0, with the *)
(* base map of the upper field named (the divisor form of                    *)
(* CURVE_PIC0_PULLBACK_BASE).                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PULLBACK_BASE = prove
 (`!k (l0:D ring) (l:B ring) (hz:A->D) h be d.
        field_extension (k,l0) hz /\ finite_extension (l0,l) be /\
        (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
        curve_fundamental_identity (k,l0,l) hz be /\
        d IN group_carrier
              (free_abelian_group {P | curve_place (k,l0) hz P}) /\
        curve_divisor_degree (k,l0) hz d = &0
        ==> curve_divisor_pullback (k,l0,l) hz be d IN
            group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
              (curve_divisor_pullback (k,l0,l) hz be d) = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fb sl fi dd d0" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(be:D->B) o (hz:A->D)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`;
                   `be:D->B`; `d:(D->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`;
                   `be:D->B`; `d:(D->bool)frag`]
      CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ANTS_TAC THENL
     [USE_THEN "fi" (fun th ->
        REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* A module structure passes to the image of a group epimorphism f whose     *)
(* kernel the scalars keep: there is a module structure on the image for     *)
(* which f is equivariant (the scalar a acts on f x as f (a x)).             *)
(* ------------------------------------------------------------------------- *)

let MODULE_EPIMORPHISM_TRANSPORT = prove
 (`!r (G:B group) (e:A->B->B) (H:C group) (f:B->C).
        module r (G,e) /\ group_epimorphism (G,H) f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G /\
               f x = group_id H
               ==> f (e a x) = group_id H)
        ==> ?e'. module r (H,e') /\
                 (!a x. a IN ring_carrier r /\ x IN group_carrier G
                        ==> f (e a x) = e' a (f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "md") (CONJUNCTS_THEN2
   (LABEL_TAC "epi") (LABEL_TAC "ker"))) THEN
  USE_THEN "epi" (fun th ->
    let th' = GEN_REWRITE_RULE I [group_epimorphism] th in
    LABEL_TAC "fh" (CONJUNCT1 th') THEN LABEL_TAC "fi" (CONJUNCT2 th')) THEN
  USE_THEN "fh" (fun th ->
    let th' = GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th in
    LABEL_TAC "fc" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] (CONJUNCT1 th')) THEN
    LABEL_TAC "fm" (CONJUNCT2 th')) THEN
  USE_THEN "md" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  (* f (e a x) depends on f x alone *)
  SUBGOAL_THEN
   `!a x y. a IN ring_carrier r /\ x IN group_carrier G /\
            y IN group_carrier G /\ (f:B->C) x = f y
            ==> f ((e:A->B->B) a x) = f (e a y)`
  (LABEL_TAC "kk") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "ker" (MP_TAC o SPECL [`a:A`; `group_div G (x:B) y`]) THEN
    USE_THEN "fh" (fun th -> USE_THEN "md" (fun md -> ASM_SIMP_TAC
     [GROUP_DIV; MATCH_MP GROUP_HOMOMORPHISM_DIV th;
      MATCH_MP MODULE_SMUL_DIV md; GROUP_DIV_REFL; GROUP_DIV_EQ_ID]));
    ALL_TAC] THEN
  (* the action on the image *)
  SUBGOAL_THEN
   `?e':A->C->C. !a x. a IN ring_carrier r /\ x IN group_carrier G
                       ==> e' a ((f:B->C) x) = f ((e:A->B->B) a x)`
  (X_CHOOSE_THEN `e':A->C->C` (LABEL_TAC "ee")) THENL
   [EXISTS_TAC
     `\(a:A) (c:C). (f:B->C)
        ((e:A->B->B) a (@x. x IN group_carrier G /\ f x = c))` THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "kk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `e':A->C->C` THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "ee" (fun th -> SIMP_TAC[th])] THEN
  SUBGOAL_THEN `abelian_group (H:C group)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`G:B group`; `H:C group`; `f:B->C`]
      ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_def] THEN
  USE_THEN "fi" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REMOVE_THEN "kk" (K ALL_TAC) THEN REMOVE_THEN "ker" (K ALL_TAC) THEN
  REMOVE_THEN "fm" (fun fm -> REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM fm; FUN_IN_IMAGE; GROUP_MUL; RING_ADD; RING_MUL;
                 RING_1]));;

(* ------------------------------------------------------------------------- *)
(* The two degeneracy maps between the function fields of the levels n and   *)
(* n l as functions: the inclusion and the substitution q -> q^l.            *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALPHA_BETA_BAR = prove
 (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
  REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM]);;

(* ========================================================================= *)
(* THE OPERATOR AT q OF THE LEVEL N AND THE SPECIALIZATION.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The specialization of the covering of X_0(N) by one chart is onto.        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_SP_EPIMORPHISM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> group_epimorphism (jzero k0 hq N,x0nq_res_pic0 k N v red)
          (x0nq_chart_sp k0 hq N sp)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_res_pic0; x0nq_chart_sp; jzero] THEN
  USE_THEN "one" (ACCEPT_TAC o MATCH_MP CURVE_CHART_SP_EPIMORPHISM));;

(* ------------------------------------------------------------------------- *)
(* In a goal whose assumptions are the facts of X0NQ_HECKE_FACTS_TAC and the *)
(* clauses of the setting (labelled as by X0NQ_JOIN_SETTING_TAC): the two    *)
(* degeneracy maps of the level N q over the level N, the inclusion al and   *)
(* the substitution be of q^q for q, are morphisms of the chart of X_0(N)    *)
(* to both charts of X_0(N q), with the residue maps (I, substitution) for   *)
(* al and (substitution, I) for be. With the identities over the base and    *)
(* on the residue curve these are the 21 antecedents of                      *)
(* CURVE_COVER_CHART_PUSH_PULL_TORIC, in its order: the covering by two      *)
(* charts, the covering by one chart, the nine clauses of al (numbers 2 to   *)
(* 10), the ten clauses of be (numbers 11 to 20). They are passed on as one  *)
(* theorem; the facts stay among the assumptions ("chq", "ack": the residue  *)
(* field; "fal", "pal", "fbe", "ibe", "dbe": the two maps over the base;     *)
(* "fl": the upper field).                                                   *)
(* ------------------------------------------------------------------------- *)

let (X0NQ_ATQ_DEGENERACY_TAC:(thm->tactic)->tactic) =
  let pp =
    let avs = fst(strip_forall(concl CURVE_COVER_CHART_PUSH_PULL_TORIC)) in
    GENL avs (MATCH_MP
      (TAUT `(a /\ b /\ c ==> d) ==> a /\ b ==> c ==> d`)
      (SPECL avs CURVE_COVER_CHART_PUSH_PULL_TORIC)) in
  fun ttac ->
  MG_X8D_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  (* the four morphisms of the charts *)
  MG_X8D_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red";
    "sp"; "sppic"; "k"; "red"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"]
   X0N_DEGENERACY_CHART_MORPHISMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HECKE_ALPHA_BETA_BAR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm1") (CONJUNCTS_THEN2
   (LABEL_TAC "cm2") (CONJUNCTS_THEN2 (LABEL_TAC "cm3")
     (LABEL_TAC "cm4")))) THEN
  (* the identities over the base *)
  MG_X8D_SPECL_TAC ["k0"; "hq"; "N"; "q"]
    JZERO_HECKE_PRIME_IDENTITIES THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fbe") (CONJUNCTS_THEN2
   (LABEL_TAC "fal") (CONJUNCTS_THEN2 (LABEL_TAC "ibe")
     (LABEL_TAC "pal")))) THEN
  MG_X8D_SPECL_TAC ["k0"; "hq"; "N"; "q"]
    FINRANK_ALONG_HECKE_BETA_BAR THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; HECKE_ALPHA_BETA_BAR] THEN
  DISCH_THEN(LABEL_TAC "dbe") THEN
  (* the identities on the residue curve *)
  USE_THEN "cov" (fun cov ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov) in
    LABEL_TAC "fl" (el 1 fs) THEN LABEL_TAC "ffb" (el 7 fs) THEN
    LABEL_TAC "fekb" (el 8 fs) THEN LABEL_TAC "ckb" (el 10 fs)) THEN
  MG_X8D_SUBGOAL_THEN
   "finite_extension (x0_function_field k N,x0_function_field k N) I /\\ \
    separable_extension (x0_function_field k N,x0_function_field k N) I /\\ \
    extension_degree (x0_function_field k N,x0_function_field k N) I = 1"
  (CONJUNCTS_THEN2 (LABEL_TAC "fI") (CONJUNCTS_THEN2 (LABEL_TAC "sI")
    (LABEL_TAC "dI"))) THENL
   [ASM_SIMP_TAC[SEPARABLE_EXTENSION_REFL; EXTENSION_DEGREE_REFL] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    ALL_TAC] THEN
  USE_THEN "fekb" (fun fe -> USE_THEN "fI" (fun fI -> USE_THEN "sI" (fun sI ->
    LABEL_TAC "iI" (MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
      (CONJ fe (CONJ fI sI))) THEN
    LABEL_TAC "pI" (MATCH_MP CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE
      (CONJ fe (CONJ fI sI)))))) THEN
  USE_THEN "fekb" (fun th gl ->
    let i = rand(concl th)
    and kb = fst(dest_pair(rand(rator(concl th)))) in
    MP_TAC(ISPECL (map (mg_x8d_term gl) ["k"; "q"; "N"] @ [kb; i])
      X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS_BASE) gl) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I; IMAGE_o]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fq") (CONJUNCTS_THEN2
   (LABEL_TAC "dq") (CONJUNCTS_THEN2 (LABEL_TAC "iq") (LABEL_TAC "pq'")))) THEN
  (* the antecedents of the push forward and of the pull back law *)
  USE_THEN "cov" (fun cov -> USE_THEN "one" (fun one ->
   USE_THEN "cm1" (fun c1 -> USE_THEN "cm3" (fun c3 ->
    USE_THEN "cm4" (fun c4 -> USE_THEN "cm2" (fun c2 ->
     let al,ph1 = dest_pair(rand(concl c1))
     and ph2 = snd(dest_pair(rand(concl c3)))
     and be,ps1 = dest_pair(rand(concl c4))
     and ps2 = snd(dest_pair(rand(concl c2))) in
     let th = SPECL [al; ph1; ph2; be; ps1; ps2]
                (MATCH_MP pp (CONJ cov one)) in
     SUBGOAL_THEN (lhand(concl th)) (LABEL_TAC "dgn") THENL
      [ASM_SIMP_TAC[I_THM; LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
     USE_THEN "dgn" (fun rest -> ttac(CONJ cov (CONJ one rest)))))))));;

(* ------------------------------------------------------------------------- *)
(* hecke_gen q keeps the kernel of the specialization of J_0(N). For a class *)
(* y of J_0(N), hecke_gen q y is the push forward along the inclusion of the *)
(* class z of J_0(N q) of the pull back, along the substitution, of a        *)
(* divisor of y. The class z is good and its pair is the pair of the two     *)
(* pull backs of SP0 y on the residue curve; SP0 of the push forward of z is *)
(* the product of the two push forwards of that pair. The four maps of       *)
(* classes on the residue curve are homomorphisms: if SP0 y is trivial, so   *)
(* are the pair of z and SP0 of the push forward.                            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_SP_HECKE_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs /\
    hecke_operators_commute_bar k0 hq N
    ==> !y. y IN group_carrier (jzero k0 hq N) /\
            x0nq_chart_sp k0 hq N sp y = group_id (x0nq_res_pic0 k N v red)
            ==> x0nq_chart_sp k0 hq N sp
                  (hecke_module_bar k0 hq N (hecke_gen q) y) =
                group_id (x0nq_res_pic0 k N v red)`,
  (* the identity class under the class map of a homomorphism *)
  let idc hom = BETA_RULE(CONJUNCT1(CONJUNCT2
                  (GEN_REWRITE_RULE I [group_homomorphism] hom))) in
  (* the class maps of the residue curve: pull back or push forward (the    *)
  (* theorem base) along the residue map of the assumption lab              *)
  let (RES_CLASS_TAC:string->thm->string->tactic) = fun lab base name ->
    USE_THEN "fekb" (fun fe -> USE_THEN lab (fun fx ->
      let kb,fb = dest_pair(rand(rator(concl fe))) and i = rand(concl fe) in
      MP_TAC(ISPECL [kb; fb; fb; i; i; rand(concl fx)] base))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[I_THM; FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC name o idc o CONJUNCT1) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "cmn")) THEN
  X0NQ_HECKE_FACTS_TAC THEN USE_THEN "set" MP_TAC THEN
  X0NQ_JOIN_SETTING_TAC THEN
  X0NQ_ATQ_DEGENERACY_TAC (fun all ->
    let cs = CONJUNCTS all in
    let pk is = end_itlist CONJ (map (fun i -> el i cs) is) in
    LABEL_TAC "pgt" (MATCH_MP CURVE_COVER_CHART_PULLBACK_GOOD_PAIR
      (pk [0; 1; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20])) THEN
    LABEL_TAC "pst" (MATCH_MP CURVE_COVER_CHART_PUSHFORWARD_SP_PAIR
      (pk [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10]))) THEN
  MG_X8D_SUBGOAL_THEN
   "!n. field_extension (k0,modular_function_field_bar k0 hq n) \
          (laurent_const k0)"
   (LABEL_TAC "mfb") THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the substitution fixes the constants of the residue curve *)
  MG_X8D_SUBGOAL_THEN
   "!c. c IN ring_carrier (x0nq_res_consts k N v red) \
        ==> laurent_qexpand k q c = c"
   (LABEL_TAC "cqr" o REWRITE_RULE[x0nq_res_consts]) THENL
   [REWRITE_TAC[x0nq_res_consts] THEN
    USE_THEN "ckb" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the four maps of classes of the residue curve keep the trivial class *)
  RES_CLASS_TAC "fq" CURVE_PIC0_PULLBACK_BASE "pb1" THEN
  RES_CLASS_TAC "fI" CURVE_PIC0_PULLBACK_BASE "pb2" THEN
  RES_CLASS_TAC "fI" CURVE_PIC0_PUSHFORWARD_BASE "pf1" THEN
  RES_CLASS_TAC "fq" CURVE_PIC0_PUSHFORWARD_BASE "pf2" THEN
  X_GEN_TAC `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  REWRITE_TAC[x0nq_chart_sp; x0nq_res_pic0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yj") (LABEL_TAC "sy")) THEN
  (* hecke_gen q y as the class of the push forward of the pull back *)
  MG_X8D_SPECL_TAC ["k0"; "hq"; "N"; "q"; "y"] JZERO_HECKE_GEN_CLASS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  (* the class z of the pull back: good, with trivial pair *)
  USE_THEN "pgt" (fun th -> USE_THEN "yj" (fun yj ->
   USE_THEN "sy" (fun sy -> USE_THEN "pb1" (fun pb1 ->
    USE_THEN "pb2" (fun pb2 ->
     let zz = MATCH_MP th (REWRITE_RULE[jzero] yj) in
     LABEL_TAC "gz" (CONJUNCT1 zz) THEN
     LABEL_TAC "pz" (REWRITE_RULE[pb1; pb2]
       (REWRITE_RULE[sy] (CONJUNCT2 zz)))))))) THEN
  (* the specialization of the push forward of z is trivial *)
  USE_THEN "pst" (fun th -> USE_THEN "gz" (fun gz ->
   USE_THEN "pz" (fun pz -> USE_THEN "pf1" (fun pf1 ->
    USE_THEN "pf2" (fun pf2 ->
     LABEL_TAC "sz" (SIMP_RULE[GROUP_MUL_LID; GROUP_ID]
       (REWRITE_RULE[pf1; pf2] (REWRITE_RULE[pz] (MATCH_MP th gz))))))))) THEN
  (* the push forward of z is the class of the push forward of the pull   *)
  (* back: a divisor of y and its pull back are divisors of degree 0      *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`;
    `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM jzero] THEN
    USE_THEN "mfb" (MP_TAC o SPEC `N:num`) THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rd")
   (CONJUNCTS_THEN2 (LABEL_TAC "r0") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    `laurent_qexpand (k0:B ring) q`;
    `@d. d IN (y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`]
   CURVE_DIVISOR_PULLBACK_BASE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pd") THEN
  USE_THEN "fal" (fun fal -> MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    rand(concl fal)] CURVE_PIC0_PUSHFORWARD_BASE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[I_THM; FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "pd" (fun pd ->
    SUBST1_TAC(SYM(MATCH_MP (CONJUNCT2 th) pd)))) THEN
  USE_THEN "sz" ACCEPT_TAC);;

(* ========================================================================= *)
(* THE KERNEL OF THE SPECIALIZATION UNDER THE GENERATORS, AND THE MODULE.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* hecke_gen l keeps the kernel of the specialization of J_0(N), for every   *)
(* prime l: at q by the theorem above; at l other than q the specialization  *)
(* of hecke_gen l y is the correspondence of l on the specialization of y    *)
(* (X0NQ_CHART_SP_HECKE_PRIME), and that correspondence keeps the trivial    *)
(* class (the same theorem at the trivial class of J_0(N)).                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_RES_HECKE_KERNEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs /\
    hecke_operators_commute_bar k0 hq N /\
    hecke_operators_commute_bar k0 hq (N * q)
    ==> !l y. prime l /\
              y IN group_carrier (jzero k0 hq N) /\
              x0nq_chart_sp k0 hq N sp y = group_id (x0nq_res_pic0 k N v red)
              ==> x0nq_chart_sp k0 hq N sp
                    (hecke_module_bar k0 hq N (hecke_gen l) y) =
                  group_id (x0nq_res_pic0 k N v red)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set")
   (CONJUNCTS_THEN2 (LABEL_TAC "cmn") (K ALL_TAC))) THEN
  USE_THEN "set" (fun set -> USE_THEN "cmn" (fun cmn ->
    LABEL_TAC "atq" (MATCH_MP X0NQ_CHART_SP_HECKE_ATQ (CONJ set cmn)))) THEN
  USE_THEN "set" (LABEL_TAC "csp" o MATCH_MP X0NQ_CHART_SP_HECKE_PRIME) THEN
  USE_THEN "set" (LABEL_TAC "sph" o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism] o
    MATCH_MP X0NQ_CHART_SP_EPIMORPHISM) THEN
  USE_THEN "set" (LABEL_TAC "mdn" o SPECL [`hq:real->B`; `N:num`] o
    MATCH_MP MODULE_HECKE_MODULE_BAR o CONJUNCT1 o
    GEN_REWRITE_RULE I [x0nq_join_setting]) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "yj") (LABEL_TAC "sy"))) THEN
  ASM_CASES_TAC `l = q:num` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "atq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` (LABEL_TAC "gl") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "csp" (fun th -> USE_THEN "pl" (fun pl -> FIRST_ASSUM(fun lq ->
    USE_THEN "yj" (fun yj ->
      SUBST1_TAC(MATCH_MP th (CONJ pl (CONJ lq yj))))))) THEN
  USE_THEN "sy" SUBST1_TAC THEN
  (* the correspondence of l keeps the trivial class *)
  USE_THEN "csp" (fun th -> USE_THEN "pl" (fun pl -> FIRST_ASSUM(fun lq ->
    MP_TAC(MATCH_MP th (CONJ pl (CONJ lq
      (ISPEC `jzero (k0:B ring) hq N` GROUP_ID))))))) THEN
  USE_THEN "mdn" (fun md -> USE_THEN "gl" (fun gl -> USE_THEN "sph"
   (fun sph -> REWRITE_TAC
     [MATCH_MP (MATCH_MP MODULE_SMUL_ID md) gl;
      CONJUNCT1(CONJUNCT2
       (GEN_REWRITE_RULE I [group_homomorphism] sph))]))) THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The Hecke module on Pic0 of the residue curve. The kernel of the          *)
(* specialization is a subgroup that the generators keep, so the Hecke       *)
(* algebra keeps it (HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN); the             *)
(* specialization is an epimorphism of the module J_0(N), and its image      *)
(* carries the module structure for which it is equivariant                  *)
(* (MODULE_EPIMORPHISM_TRANSPORT).                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_RES_HECKE_MODULE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs /\
    hecke_operators_commute_bar k0 hq N /\
    hecke_operators_commute_bar k0 hq (N * q)
    ==> ?ep. module hecke_alg (x0nq_res_pic0 k N v red,ep) /\
             (!t y. t IN ring_carrier hecke_alg /\
                    y IN group_carrier (jzero k0 hq N)
                    ==> x0nq_chart_sp k0 hq N sp
                          (hecke_module_bar k0 hq N t y) =
                        ep t (x0nq_chart_sp k0 hq N sp y))`,
  let ker = "group_kernel (jzero k0 hq N,x0nq_res_pic0 k N v red) \
               (x0nq_chart_sp k0 hq N sp)" in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" (LABEL_TAC "kerl" o MATCH_MP X0NQ_RES_HECKE_KERNEL) THEN
  USE_THEN "hyp" (LABEL_TAC "set" o CONJUNCT1) THEN
  USE_THEN "set" (LABEL_TAC "epi" o MATCH_MP X0NQ_CHART_SP_EPIMORPHISM) THEN
  USE_THEN "epi" (LABEL_TAC "ksub" o MATCH_MP SUBGROUP_GROUP_KERNEL o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  USE_THEN "set" (LABEL_TAC "mdn" o SPECL [`hq:real->B`; `N:num`] o
    MATCH_MP MODULE_HECKE_MODULE_BAR o CONJUNCT1 o
    GEN_REWRITE_RULE I [x0nq_join_setting]) THEN
  MG_X8D_SPECL_TAC
   ["hecke_alg"; "jzero k0 hq N"; "hecke_module_bar k0 hq N";
    "x0nq_res_pic0 k N v red"; "x0nq_chart_sp k0 hq N sp"]
   MODULE_EPIMORPHISM_TRANSPORT THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(num->num)->int` THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tt") (CONJUNCTS_THEN2
   (LABEL_TAC "yj") (LABEL_TAC "sy"))) THEN
  (* the Hecke algebra keeps the kernel *)
  MG_X8D_SPECL_TAC
   ["jzero k0 hq N"; "hecke_module_bar k0 hq N"; ker; "t"; "x"]
   HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `l:num` THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "mdn" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "kerl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_x0inst_reshecke_saved_interface;;
type_invention_error := mg_x0inst_reshecke_saved_tie;;
