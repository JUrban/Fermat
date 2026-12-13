(* ========================================================================= *)
(* THE COMPONENT MAP OF X_0(N q) AT q UNDER THE HECKE OPERATORS OF THE       *)
(* PRIMES l NOT DIVIDING N q: T_l ACTS ON THE COMPONENTS AS l + 1.           *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml): the          *)
(* covering of X_0(N q) by two charts at q has the supersingular places of   *)
(* X_0(N) in characteristic q as its crossings, with the widths              *)
(* place_width_char, and the classes of J_0(N q) fixed by the inertia group  *)
(* at q have a component in the component group of the widths. For a prime   *)
(* l not dividing N q the operator hecke_gen l is the correspondence of the  *)
(* two degeneracy maps between the coverings of the levels N q and N q l     *)
(* (X0NQ_TOWER_CORRESPONDENCE_TAC of FLT/mg_x0inst_hecke.ml). Here:          *)
(*  - X0NQ_TOWER_CROSSING_OFFDIAG: a crossing of the level N l whose images  *)
(*    under the two maps are different crossings of the level N has, along   *)
(*    the inclusion, the ramification index equal to the width of its image  *)
(*    (X0NQ_TOWER_NODE_WIDTH of FLT/mg_x0tower_nodewidth.ml in the           *)
(*    terms of two enumerations of the crossings);                           *)
(*  - X0NQ_COMP_HECKE: the component of hecke_gen l x is the (l + 1)-th      *)
(*    power of the component of x, for every class x fixed by the inertia    *)
(*    group (CURVE_COVER_CORRESPONDENCE_COMPONENT_FIXED_CLASS of             *)
(*    FLT/mg_cover_corr_offdiag.ml: both degeneracy maps have degree         *)
(*    l + 1 on the residue curves, and the crossings with two different      *)
(*    images are fully ramified along the inclusion).                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_comphecke_saved_tie = !type_invention_error;;
(* The needs lines: the covering vocabulary first.                           *)
type_invention_error := false;;
needs "FLT/mg_cover_corr_offdiag.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_fixed.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_nodecount.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_nodewidth.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := true;;

let mg_x0inst_comphecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE CROSSINGS OF THE LEVEL N l WITH TWO DIFFERENT IMAGES.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let xs enumerate places of X_0(N) one to one and xs' supersingular        *)
(* places of X_0(N l), with xs (pe e) the restriction of xs' e along the     *)
(* inclusion and xs (pf e) its restriction along the substitution            *)
(* f(q) -> f(q^l). Where pf e and pe e differ, the ramification index of     *)
(* xs' e over xs (pe e) along the inclusion is the width of xs (pe e).       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_CROSSING_OFFDIAG = prove
 (`!(k:A ring) q N l mm mm'
    (xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool) xs' pe pf.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\
        (!e e'. e < mm /\ e' < mm /\ xs e = xs e' ==> e = e') /\
        (!e. e < mm' ==> xs' e IN ss_places q (N * l) k) /\
        (!e. e < mm' ==> pe e < mm) /\
        (!e. e < mm' ==> pf e < mm) /\
        (!e. e < mm'
             ==> xs (pe e) =
                 {c | c IN ring_carrier(x0_function_field k N) /\
                      c IN xs' e}) /\
        (!e. e < mm'
             ==> xs (pf e) =
                 {c | c IN ring_carrier(x0_function_field k N) /\
                      laurent_qexpand k l c IN xs' e})
        ==> !e. e < mm' /\ ~(pf e = pe e)
                ==> ramification_index
                     (subring_generated (x0_function_field k N) (xs (pe e)),
                      subring_generated (x0_function_field k (N * l))
                        (xs' e)) I
                     {z | z IN xs' e /\
                          (z = ring_0(x0_function_field k (N * l)) \/
                           ~(ring_inv(x0_function_field k (N * l)) z IN
                             xs' e))} =
                    place_width_char k q N (xs (pe e))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk ac pq ch n0 qn pl lq inj ss pem pfm ce cf" THEN
  X_GEN_TAC `e:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "ne")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `l:num`;
    `(xs':num->(((1->num)->A)#((1->num)->A)->bool)->bool) e`]
   X0NQ_TOWER_NODE_WIDTH) THEN
  USE_THEN "ce" (fun th -> USE_THEN "em" (fun em ->
    REWRITE_TAC[GSYM(MATCH_MP th em)])) THEN
  USE_THEN "cf" (fun th -> USE_THEN "em" (fun em ->
    REWRITE_TAC[GSYM(MATCH_MP th em)])) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPLICATE_TAC 8 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [USE_THEN "ss" MATCH_MP_TAC THEN USE_THEN "em" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "inj" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pem" MATCH_MP_TAC THEN USE_THEN "em" ACCEPT_TAC;
    USE_THEN "pfm" MATCH_MP_TAC THEN USE_THEN "em" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE COMPONENT OF hecke_gen l x.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a prime l not dividing N q and a class x of J_0(N q) fixed by the     *)
(* inertia group at q, the component of hecke_gen l x is the (l + 1)-th      *)
(* power of the component of x.                                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COMP_HECKE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs /\
    hecke_operators_commute_bar k0 hq (N * q)
    ==> !l x. prime l /\ ~(l divides N * q) /\
              x IN group_carrier (jzero k0 hq (N * q)) /\
              (!sg. sg IN group_carrier
                      (inertia_group (rational_field,k0) hq
                         (subring_generated k0 v) m)
                    ==> IMAGE (frag_extend
                          (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                          x = x)
              ==> curve_cover_component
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
                    mm (adom,t1,wd)
                    (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
                  group_pow (FST (character_component_group {e | e < mm} wd))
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
                     mm (adom,t1,wd) x)
                   (l + 1)`,
  let c4a =
    let th = REWRITE_RULE[curve_cover_correspondence] (MATCH_MP
      (TAUT `(a /\ b /\ c /\ p1 /\ p2 /\ p3 /\ d /\ r ==> t)
             ==> a ==> d /\ r ==> b /\ c ==> p1 /\ p2 /\ p3 ==> t`)
      (SPEC_ALL CURVE_COVER_CORRESPONDENCE_COMPONENT_FIXED_CLASS)) in
    let cv,rest1 = dest_imp(concl th) in
    let dr,rest2 = dest_imp rest1 in
    let th2 = UNDISCH(UNDISCH th) in
    let vs = subtract (frees rest2) (union (frees cv) (frees dr)) in
    let th3 = DISCH dr (GENL vs th2) in
    let ig = find (fun v -> fst(dest_var v) = "ig") (frees dr) in
    GEN_ALL(DISCH cv (GEN ig th3))
  and op = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b ==> d) ==> a ==> b ==> d`)
    (SPEC_ALL CURVE_COVER_ORBITS_OF_PARAMETERS))
  and igt =
   `{(laurent_coeffmap (k0:B ring,k0) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "hc")) THEN
  MAP_EVERY X_GEN_TAC
   [`l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "ln") (CONJUNCTS_THEN2 (LABEL_TAC "xj") (LABEL_TAC "xf")))) THEN
  SUBGOAL_THEN `~(l = q) /\ ~(l divides N)`
   (CONJUNCTS_THEN2 (LABEL_TAC "lq") (LABEL_TAC "lN")) THENL
   [USE_THEN "ln" (fun th ->
      MESON_TAC[th; DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL]);
    ALL_TAC] THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  (* the two clauses on the pairs of the inertia group (the types of the     *)
  (* function field and of the residue curve of the upper level are put in   *)
  (* now: the statement is kept among the assumptions)                       *)
  USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (INST_TYPE
   [`:((1->num)->B)#((1->num)->B)->bool`,`:D`;
    `:((1->num)->A)#((1->num)->A)->bool`,`:E`] (MATCH_MP c4a cov)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC
       `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
      STRIP_TAC THEN
      MG_X8_SPECL_TAC
       [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "y"]
       X0NQ_INERTIA_DESCENT THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP op cov))) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN GEN_TAC THEN
        DISCH_TAC THEN
        USE_THEN "cov" (fun cov -> MG_X8_SPECL_TAC
         [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m";
          Xv "red"; Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red";
          Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2";
          Xv "mm"; Xv "adom"; Xv "xs"; Xt(rand(rand(concl cov))); Xv "sg"]
         X0NQ_INERTIA_AUTOMORPHISM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
        MG_X8_SPECL_TAC
         [Xv "k"; Xv "k0"; Xv "hq"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
         X0NQ_INERTIA_BASE THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "inf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    DISCH_THEN(LABEL_TAC "c4i")] THEN
  (* the correspondence of l between the coverings of the levels N q, N q l  *)
  X0NQ_TOWER_CORRESPONDENCE_TAC (LABEL_TAC "corr") THEN
  (* hecke_gen l x is the class of the image of a divisor of x               *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  (* the inclusion has the fundamental identity, both maps have one degree,  *)
  (* the crossings with two images are fully ramified along the inclusion    *)
  USE_THEN "c4i" (fun c4i -> USE_THEN "corr" (fun corr ->
    MP_TAC(MATCH_MP c4i (CONJUNCT2 corr)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cov" (fun cov -> USE_THEN "fI" (fun fI ->
        USE_THEN "sI" (fun sI ->
          ACCEPT_TAC(MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
           (CONJ (el 8 (CONJUNCTS
                   (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)))
                 (CONJ fI sI))))));
      MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
        X0NQ_TOWER_RESIDUE_DEGREE_CASES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "corr" (fun corr ->
        let cs = CONJUNCTS corr in
        let nd = CONJUNCTS(MATCH_MP
                   CURVE_TWO_COMPONENT_COVERING_NODES (el 0 cs))
        and ndp = CONJUNCTS(MATCH_MP
                   CURVE_TWO_COMPONENT_COVERING_NODES (el 1 cs))
        and cb = CONJUNCTS(MATCH_MP
                   CURVE_COVER_MORPHISM_CROSSINGS (el 2 cs))
        and ci = CONJUNCTS(MATCH_MP
                   CURVE_COVER_MORPHISM_CROSSINGS (el 3 cs)) in
        MP_TAC(ISPECL
         [`k:A ring`; `q:num`; `N:num`; `l:num`; `mm:num`; `mm':num`;
          `xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `xs':num->(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `pe:num->num`; `pf:num->num`] X0NQ_TOWER_CROSSING_OFFDIAG) THEN
        ANTS_TAC THENL
         [REPLICATE_TAC 8
           (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
          REPEAT CONJ_TAC THENL
           [ACCEPT_TAC(el 3 nd);
            GEN_TAC THEN DISCH_THEN(fun em ->
              ACCEPT_TAC(CONJUNCT1(MATCH_MP (el 5 ndp) em)));
            ACCEPT_TAC(el 0 ci);
            ACCEPT_TAC(el 0 cb);
            GEN_TAC THEN DISCH_THEN(fun em -> ACCEPT_TAC
             (REWRITE_RULE[I_THM] (CONJUNCT1(MATCH_MP (el 2 ci) em))));
            GEN_TAC THEN DISCH_THEN(fun em ->
              ACCEPT_TAC(CONJUNCT1(MATCH_MP (el 2 cb) em)))];
          DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
          CONV_TAC SYM_CONV THEN
          USE_THEN "adm" (MP_TAC o SPEC `(pe:num->num) e`) THEN
          ANTS_TAC THENL
           [MATCH_MP_TAC(el 0 ci) THEN ASM_REWRITE_TAC[];
            DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]])];
    ALL_TAC] THEN
  (* at the class x                                                          *)
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "xj" (ACCEPT_TAC o REWRITE_RULE[jzero]);
      REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN USE_THEN "xf" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  (* the degree of the substitution on the residue curves is l + 1           *)
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_DEGREE_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "lN" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0inst_comphecke_saved_interface;;
type_invention_error := mg_x0inst_comphecke_saved_tie;;
