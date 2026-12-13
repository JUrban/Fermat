(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE REDUCTIONS OF A DIVISOR OF   *)
(* X_0(N p) WHOSE TWO PUSH FORWARDS TO X_0(N) ARE PRINCIPAL.                 *)
(*                                                                           *)
(* k is algebraically closed and algebraic over the rationals through h, p   *)
(* a prime not dividing N, (v,m) a place of k over p with the residue field  *)
(* kr. The function field of X_0(N p) over k has the covering by two charts  *)
(* of the chosen instance (mg_ip_cover of FLT/mg_ip_defs.ml), with the       *)
(* place maps pm1, pm2 into the places of the residue curve                  *)
(* x0_function_field kr N; al and be are the two degeneracy maps of the      *)
(* function field of X_0(N) into that of X_0(N p), Frob the Frobenius map of *)
(* the places of the residue curve (frob_on_places_geom_level kr p N) on     *)
(* divisors.                                                                 *)
(*                                                                           *)
(*  MG_IP_PUSHFORWARD_REDUCTIONS  for a divisor d with support in the two    *)
(*     chart domains, the image under the place map sp of the level N of the *)
(*     push forward of d along al is red1 d + Frob (red2 d), and along be it *)
(*     is Frob (red1 d) + red2 d: the cross terms of the two reductions.     *)
(*  MG_IP_P6  if d is admissible and both push forwards of d are principal,  *)
(*     then red1 d + Frob (red2 d) and Frob (red1 d) + red2 d are principal  *)
(*     divisors of the residue curve (stated for some admissible d' with     *)
(*     d' - d principal: d' = d serves).                                     *)
(*                                                                           *)
(* How the proofs go. A morphism of charts (component_chart_morphism of      *)
(* FLT/mg_cover_corr_defs.ml) reads the place map of the restriction of      *)
(* a place of the upper chart domain off the residue map; a place of degree  *)
(* 1 is pushed forward to its restriction; so the image under the lower      *)
(* place map of the push forward of a divisor with support in two disjoint   *)
(* upper chart domains is the sum of the restrictions along the two residue  *)
(* maps of its two reductions (CURVE_COVER_CHART_PLACE_MAP_PUSHFORWARD: no   *)
(* covering of the lower curve is asked, only its place map). For the two    *)
(* degeneracy maps the four morphisms of charts have the identity and the    *)
(* substitution T -> T^p as residue maps: the restriction along the identity *)
(* is the place itself, along the substitution it is the Frobenius map of    *)
(* the places. The place map of the level N of a place specialization        *)
(* carries principal divisors to principal divisors (it is compatible with   *)
(* a homomorphism of the groups of classes).                                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_push_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_degen.ml";;
(* the files that the next line still reads are read with real on top,   *)
(* then complex, num, int                                                *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_norms.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_bound.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := true;;

let mg_ip_push_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place is a set of elements of the field.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_SUBSET_CARRIER = prove
 (`!k l (h:A->B) w. curve_place (k,l) h w ==> w SUBSET ring_carrier l`,
  REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place map of the restriction of a place of the upper chart domain     *)
(* along a morphism of charts.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_PLACE_MAP_PUSHFORWARD = prove
 (`!k l (h:A->B) (fb:C ring) w r dom pm (l':D ring) (w':D->bool)
    (r':D->E) dom' pm' be (ps:C->E) P.
        field_extension (k,l) h /\ algebraic_extension (l,l') be /\
        curve_place (k,l') (be o h) P /\
        curve_place_degree (k,l') (be o h) P = 1 /\
        component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
          (be,ps) /\
        P IN dom'
        ==> frag_extend (frag_of o pm)
              (curve_divisor_pushforward (l,l') be (frag_of P)) =
            frag_of {c | c IN ring_carrier fb /\ ps c IN pm' P}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_morphism] THEN
  INTRO_TAC "fe ae pl deg (mint mpl) pin" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `be:B->D`;
                 `P:D->bool`] CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_OF; o_THM] THEN AP_TERM_TAC THEN
  REMOVE_THEN "mpl" (MP_TAC o SPEC `P:D->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* The restriction along the identity of the reduction of a divisor is the   *)
(* reduction: the places of the residue curve are sets of its elements.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_RESTRICT_ID = prove
 (`!k l (h:A->B) kb (fb:C ring) (hb:E->C) dom (dom':(B->bool)->bool) pm.
        (!P. P IN dom ==> curve_place (k,l) h P /\ ~(P IN dom')) /\
        (!P. curve_place (k,l) h P ==> curve_place (kb,fb) hb (pm P))
        ==> !d. frag_extend
                 (frag_of o (\y. {c | c IN ring_carrier fb /\ I c IN y}))
                 (curve_chart_reduction (dom,pm) d) =
                curve_chart_reduction (dom,pm) d`,
  REPEAT GEN_TAC THEN INTRO_TAC "dp pp" THEN
  MATCH_MP_TAC(MESON[SUBSET_UNIV]
   `(!d:(B->bool)frag. frag_support d SUBSET (:B->bool) ==> Q d)
    ==> !d. Q d`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_0; CURVE_CHART_REDUCTION_SUB;
              FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_OF] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; o_THM; I_THM] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`kb:E ring`; `fb:C ring`; `hb:E->C`;
                 `(pm:(B->bool)->(C->bool)) P`]
    CURVE_PLACE_SUBSET_CARRIER) THEN
  ANTS_TAC THENL
   [USE_THEN "pp" MATCH_MP_TAC THEN
    REMOVE_THEN "dp" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two disjoint chart domains of places of degree 1 over one lower place     *)
(* map: the image under the lower place map of the push forward of a divisor *)
(* with support in the two domains is the sum of the restrictions along the  *)
(* two residue maps of its two reductions. No covering of the lower curve is *)
(* asked (CURVE_COVER_CHART_PUSHFORWARD_REDUCTION of FLT/                    *)
(* mg_cover_one_push.ml is the form for a covering of the lower curve by one *)
(* chart).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PLACE_MAP_PUSHFORWARD = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) (fb0:E ring) w0 r0 dom0 pm0
    (w1:B->bool) (r1:B->C) dom1 pm1 (w2:B->bool) (r2:B->C) dom2 pm2
    al (ph1:E->C) (ph2:E->C).
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (al,ph1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (al,ph2) /\
     (!P. P IN dom1 ==> curve_place (k,l) h P /\ ~(P IN dom2)) /\
     (!P. P IN dom2 ==> curve_place (k,l) h P /\ ~(P IN dom1)) /\
     (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
     field_extension (k,l0) hz /\ algebraic_extension (l0,l) al /\
     (!c. c IN ring_carrier k ==> al(hz c) = h c)
     ==> !d. curve_cover_good_divisor (dom1,dom2) d
             ==> frag_extend (frag_of o pm0)
                   (curve_divisor_pushforward (l0,l) al d) =
                 frag_add
                  (frag_extend
                    (frag_of o
                     (\y. {c | c IN ring_carrier fb0 /\ ph1 c IN y}))
                    (curve_chart_reduction (dom1,pm1) d))
                  (frag_extend
                    (frag_of o
                     (\y. {c | c IN ring_carrier fb0 /\ ph2 c IN y}))
                    (curve_chart_reduction (dom2,pm2) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mor1 mor2 d1 d2 dg fe ae sl" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(al:D->B) o (hz:A->D)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cp")
   (CONJUNCTS_THEN2 (LABEL_TAC "cd") (K ALL_TAC))) THEN
  REWRITE_TAC[curve_cover_good_divisor] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; CURVE_CHART_REDUCTION_0;
              CURVE_CHART_REDUCTION_SUB; FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_UNION] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [USE_THEN "d1" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "dg" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:D ring`; `hz:A->D`; `fb0:E ring`; `w0:D->bool`;
      `r0:D->E`; `dom0:(D->bool)->bool`; `pm0:(D->bool)->(E->bool)`;
      `l:B ring`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `al:D->B`; `ph1:E->C`; `P:B->bool`]
     COMPONENT_CHART_MORPHISM_PLACE_MAP_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF; FRAG_EXTEND_OF; FRAG_EXTEND_0;
                    o_THM;
                    FRAG_MODULE `frag_add (x:(E->bool)frag) frag_0 = x`];
    USE_THEN "d2" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "dg" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:D ring`; `hz:A->D`; `fb0:E ring`; `w0:D->bool`;
      `r0:D->E`; `dom0:(D->bool)->bool`; `pm0:(D->bool)->(E->bool)`;
      `l:B ring`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `al:D->B`; `ph2:E->C`; `P:B->bool`]
     COMPONENT_CHART_MORPHISM_PLACE_MAP_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF; FRAG_EXTEND_OF; FRAG_EXTEND_0;
                    o_THM;
                    FRAG_MODULE `frag_add frag_0 (x:(E->bool)frag) = x`]]);;

(* ------------------------------------------------------------------------- *)
(* The place map of the level N of a place specialization carries principal  *)
(* divisors of X_0(N) to principal divisors of the residue curve: it is      *)
(* compatible with a homomorphism of the groups of classes.                  *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPECIALIZATION_PRINCIPAL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic D.
        field k0 /\ ring_homomorphism (rational_field,k0) hq /\ ~(N = 0) /\
        field k /\
        place_specialization k k0 hq N q v m red sp sppic /\
        D IN curve_principal_divisors
              (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
        ==> frag_extend (frag_of o sp) D IN
            curve_principal_divisors (k,x0_function_field k N)
                                     (laurent_const k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "f0 hh nz fk ps dp" THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fl0" o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "flb" o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hp")] THEN
  SUBGOAL_THEN
   `D IN group_carrier
          (free_abelian_group
            {w | curve_place (k0,modular_function_field_bar k0 hq N)
                             (laurent_const (k0:B ring)) w}) /\
    curve_divisor_degree (k0,modular_function_field_bar k0 (hq:real->B) N)
                         (laurent_const k0) D = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "dp" MP_TAC THEN
      REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN SIMP_TAC[];
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_DEGREE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ps" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [place_specialization] th) in
    LABEL_TAC "hom" (el 1 cs) THEN
    MP_TAC(SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
      (GEN_REWRITE_RULE I [place_spec_sp_pic0_compat] (last cs)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `D':((((1->num)->A)#((1->num)->A)->bool)->bool)frag`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "deq") (LABEL_TAC "sq"))))) THEN
  REMOVE_THEN "deq" SUBST_ALL_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`; lhand w] CURVE_PIC0_EQ_ID)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "sq" (fun th -> REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hom" MP_TAC THEN REWRITE_TAC[group_homomorphism; jzero] THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* THE CHOSEN INSTANCE.                                                      *)
(* ========================================================================= *)

(* The assumptions with the labels of a list, in that order; a variable of   *)
(* the goal or of an assumption by its name, as a witness.                   *)
let mg_ip_push_labels_then (ls:string list) (ttac:thm list -> tactic)
    : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) ls) (asl,w);;

let mg_ip_push_named (s:string) : tactic = fun (asl,w) ->
  let fvs = itlist (union o frees o concl o snd) asl (frees w) in
  EXISTS_TAC (find (fun x -> fst(dest_var x) = s) fvs) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The cross terms: the place map sp of the level N of the instance on the   *)
(* two push forwards of a divisor with support in the chart domains.         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_PUSHFORWARD_REDUCTIONS = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m dom1 pm1 dom2 pm2 rest.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    mg_ip_cover k h N p (v,m) = (((dom1,pm1),(dom2,pm2)),rest)
    ==> ?sp sppic.
          place_specialization (quotient_ring (subring_generated k v) m)
            k h N p v m (ring_coset (subring_generated k v) m) sp sppic /\
          (!d. curve_cover_good_divisor (dom1,dom2) d
               ==> frag_extend (frag_of o sp)
                     (curve_divisor_pushforward
                       (modular_function_field_bar k h N,
                        modular_function_field_bar k h (N * p))
                       (hecke_alpha_bar k N p) d) =
                   frag_add (curve_chart_reduction (dom1,pm1) d)
                    (frag_extend
                      (frag_of o
                       frob_on_places_geom_level
                        (quotient_ring (subring_generated k v) m) p N)
                      (curve_chart_reduction (dom2,pm2) d)) /\
                   frag_extend (frag_of o sp)
                     (curve_divisor_pushforward
                       (modular_function_field_bar k h N,
                        modular_function_field_bar k h (N * p))
                       (hecke_beta_bar k N p) d) =
                   frag_add
                    (frag_extend
                      (frag_of o
                       frob_on_places_geom_level
                        (quotient_ring (subring_generated k v) m) p N)
                      (curve_chart_reduction (dom1,pm1) d))
                    (curve_chart_reduction (dom2,pm2) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ae nz pp p2 nd lo cov" THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ae" MP_TAC THEN
    SMT_TAC[algebraic_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "pp" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "set")] THEN
  (* the chosen instance in its explicit form *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_INSTANCE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MG_IP_COVER_EXPLICIT) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "ceq" (el 0 cs) THEN LABEL_TAC "ps" (el 3 cs) THEN
    LABEL_TAC "pt" (el 4 cs) THEN LABEL_TAC "cv" (el 5 cs))) THEN
  USE_THEN "cov" (fun th1 -> USE_THEN "ceq" (fun th2 ->
    MP_TAC(TRANS (SYM th1) th2))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  (* the four morphisms of charts at the place map of the instance *)
  mg_ip_push_labels_then ["set"; "ps"; "pt"] (fun ths ->
    MP_TAC(MATCH_MP X0N_DEGENERACY_CHART_MORPHISMS
     (end_itlist CONJ (CONJUNCTS (el 0 ths) @ tl ths)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm1") (CONJUNCTS_THEN2
   (LABEL_TAC "cm2") (CONJUNCTS_THEN2 (LABEL_TAC "cm3")
     (LABEL_TAC "cm4")))) THEN
  (* the chart domains: places of degree 1, disjoint; the place maps *)
  USE_THEN "cv" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "dg" (el 4 fs)) THEN
  USE_THEN "cv" (fun th ->
    let dj = MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT th in
    LABEL_TAC "dj1" (CONJUNCT1 dj) THEN LABEL_TAC "dj2" (CONJUNCT2 dj)) THEN
  USE_THEN "cv" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pmp1" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "pmp2" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  (* the two degeneracy maps over k *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fe0")] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "aal" o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "abe" o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> hecke_alpha_bar (k:A ring) N p (laurent_const k c) =
             laurent_const k c) /\
    (!c. c IN ring_carrier k
         ==> hecke_beta_bar (k:A ring) N p (laurent_const k c) =
             laurent_const k c)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sal") (LABEL_TAC "sbe")) THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  (* along al: the identity on the first chart, T -> T^p on the second;  *)
  (* along be: T -> T^p on the first chart, the identity on the second   *)
  mg_ip_push_labels_then
   ["cm1"; "cm3"; "dj1"; "dj2"; "dg"; "fe0"; "aal"; "sal"] (fun ths ->
    LABEL_TAC "ral" (MATCH_MP CURVE_COVER_CHART_PLACE_MAP_PUSHFORWARD
     (end_itlist CONJ ths))) THEN
  mg_ip_push_labels_then
   ["cm4"; "cm2"; "dj1"; "dj2"; "dg"; "fe0"; "abe"; "sbe"] (fun ths ->
    LABEL_TAC "rbe" (MATCH_MP CURVE_COVER_CHART_PLACE_MAP_PUSHFORWARD
     (end_itlist CONJ ths))) THEN
  mg_ip_push_labels_then ["dj1"; "pmp1"] (fun ths ->
    LABEL_TAC "id1" (CONV_RULE(DEPTH_CONV ETA_CONV)
     (MATCH_MP CURVE_CHART_REDUCTION_RESTRICT_ID (end_itlist CONJ ths)))) THEN
  mg_ip_push_labels_then ["dj2"; "pmp2"] (fun ths ->
    LABEL_TAC "id2" (CONV_RULE(DEPTH_CONV ETA_CONV)
     (MATCH_MP CURVE_CHART_REDUCTION_RESTRICT_ID (end_itlist CONJ ths)))) THEN
  mg_ip_push_named "sp" THEN mg_ip_push_named "sppic" THEN
  CONJ_TAC THENL [USE_THEN "ps" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` THEN
  DISCH_TAC THEN
  USE_THEN "ral" (MP_TAC o
    SPEC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "rbe" (MP_TAC o
    SPEC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "id1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "id2" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM frob_on_places_geom_level; ETA_AX] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])));;

(* ------------------------------------------------------------------------- *)
(* An admissible divisor whose two push forwards to X_0(N) are principal:    *)
(* the sums of the cross terms of its reductions are principal divisors of   *)
(* the residue curve. The statement asks for an admissible divisor d' with   *)
(* d' - d principal: the divisor itself is the witness.                      *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P6 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m dom1 pm1 dom2 pm2 rest d.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    mg_ip_cover k h N p (v,m) = (((dom1,pm1),(dom2,pm2)),rest) /\
    d IN group_carrier
          (free_abelian_group
            {w | curve_place (k,modular_function_field_bar k h (N * p))
                             (laurent_const k) w}) /\
    curve_cover_admissible v
      (x0_function_field (quotient_ring (subring_generated k v) m) N,
       laurent_const (quotient_ring (subring_generated k v) m) o
       ring_coset (subring_generated k v) m)
      (dom1,pm1) (dom2,pm2) d /\
    curve_divisor_pushforward
      (modular_function_field_bar k h N,
       modular_function_field_bar k h (N * p)) (hecke_alpha_bar k N p) d IN
    curve_principal_divisors (k,modular_function_field_bar k h N)
      (laurent_const k) /\
    curve_divisor_pushforward
      (modular_function_field_bar k h N,
       modular_function_field_bar k h (N * p)) (hecke_beta_bar k N p) d IN
    curve_principal_divisors (k,modular_function_field_bar k h N)
      (laurent_const k)
    ==> let kr = quotient_ring (subring_generated k v) m in
        let frb = frag_extend (frag_of o frob_on_places_geom_level kr p N)
        and pr = curve_principal_divisors (kr,x0_function_field kr N)
                   (laurent_const kr) in
        ?d'. curve_cover_admissible v
               (x0_function_field kr N,
                laurent_const kr o ring_coset (subring_generated k v) m)
               (dom1,pm1) (dom2,pm2) d' /\
             frag_sub d' d IN
             curve_principal_divisors
               (k,modular_function_field_bar k h (N * p)) (laurent_const k) /\
             frag_add (curve_chart_reduction (dom1,pm1) d')
                      (frb (curve_chart_reduction (dom2,pm2) d')) IN pr /\
             frag_add (frb (curve_chart_reduction (dom1,pm1) d'))
                      (curve_chart_reduction (dom2,pm2) d') IN pr`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ae nz pp p2 nd lo cov dd adm pal pbe" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EXISTS_TAC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ ring_homomorphism (rational_field,k) (h:real->A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fk") (LABEL_TAC "hh")) THENL
   [USE_THEN "ae" MP_TAC THEN
    SMT_TAC[algebraic_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fkr" o el 7 o CONJUNCTS) THEN
  mg_ip_push_labels_then
   ["ac"; "ae"; "nz"; "pp"; "p2"; "nd"; "lo"; "cov"] (fun ths ->
    MP_TAC(MATCH_MP MG_IP_PUSHFORWARD_REDUCTIONS (end_itlist CONJ ths))) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "ps") (LABEL_TAC "red"))) THEN
  USE_THEN "red" (MP_TAC o
    SPEC `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`) THEN
  ANTS_TAC THENL
   [USE_THEN "adm" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[curve_cover_admissible]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "adm" ACCEPT_TAC;
    SUBGOAL_THEN
     `frag_sub (d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag) d =
      frag_0`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h (N * p)`;
      `laurent_const (k:A ring)`] CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `(N:num) * p`]
        MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP];
    mg_ip_push_labels_then ["fk"; "hh"; "nz"; "fkr"; "ps"; "pal"]
     (fun ths -> ACCEPT_TAC(MATCH_MP PLACE_SPECIALIZATION_PRINCIPAL
       (end_itlist CONJ ths)));
    mg_ip_push_labels_then ["fk"; "hh"; "nz"; "fkr"; "ps"; "pbe"]
     (fun ths -> ACCEPT_TAC(MATCH_MP PLACE_SPECIALIZATION_PRINCIPAL
       (end_itlist CONJ ths)))]);;

the_interface := mg_ip_push_saved_interface;;
type_invention_error := mg_ip_push_saved_tie;;
