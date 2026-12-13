(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the one-sided divisor  *)
(* laws of a model.                                                          *)
(*                                                                           *)
(* A prolongation tuple with the four laws of a model (the two divisor laws  *)
(* and the two cusp laws, all on the functions that are units of both        *)
(* rings) satisfies:                                                         *)
(*  - X0NQ_DIVISOR_LAW_SND_ONE_SIDED: the second divisor law for every unit  *)
(*    f of the second ring (no condition on the first ring);                 *)
(*  - X0NQ_MODULAR_UNIT_DIVISOR_LAWS: the first divisor law and the cusp law *)
(*    at infinity for the modular unit u = Delta(z) / Delta(q z), whose      *)
(*    second residue is zero.                                                *)
(*                                                                           *)
(* How the proofs go. Write u' for the image of u under the Atkin-Lehner     *)
(* involution (it is q^12 / u), vt = u j / j(q^q), vt' for its image, and    *)
(* hh = j(q^q) / j. The functions u' and vt' are units of the second ring    *)
(* that are not units of the first. At an affine place y of X_0(N) over k    *)
(* that the square of Frobenius moves, y is not supersingular, u' has order  *)
(* 0 at the places over y and its second residue, the first residue of u,    *)
(* has order 0 at y; at a place y that is not affine the same holds for      *)
(* vt', whose second residue has the value 1 at y. The compensation theorem  *)
(* (X0NQ_DIVISOR_LAW_SND_OF_COMPENSATOR) then gives the second law for f at  *)
(* y. For the unit: at an affine y both sides of the first law are 0; at a   *)
(* place y that is not affine, and on the infinity side, u = vt * hh, where  *)
(* hh is a unit of both rings (X0NQ_JQ_RATIO_TWO_SIDED: the involution       *)
(* exchanges j and j(q^q)), so the law of the model holds for hh, and vt     *)
(* adds 0 to both sides (X0NQ_UNIT_FILTER_IMAGE_SPLIT).                      *)
(*                                                                           *)
(* The statements on vt are X0NQ_TUPLE_CUSP_UNIT of                          *)
(* FLT/mg_x0model_cuspunit.ml, as is X0NQ_ATKIN_LEHNER_BAR_J (the            *)
(* involution exchanges j and j(q^q)); the statement on the supersingular    *)
(* places is X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM of                            *)
(* FLT/mg_x0node_attach.ml.                                                  *)
(*                                                                           *)
(* The needs lines stand in the order of a fresh load (the last of them is   *)
(* there for the reductions of j and j(q^q) modulo v, the theorems of        *)
(* FLT/modcurve_residuejfun.ml). The file pins the numeral priorities        *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)

let mg_x0model_onesided_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cuspunit.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_compensate.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_tuple.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
(* The priorities in front of the next needs line make its files be read     *)
(* under orders of the numeral priorities under which they have been read    *)
(* before.                                                                   *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_gauss_base.ml";;
type_invention_error := true;;

let mg_x0model_onesided_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The involution and the functions j, j(q^q)                                *)
(* ------------------------------------------------------------------------- *)

(* The ratio j(q^q) / j is a unit of both rings of a prolongation tuple      *)
(* (q a prime that does not divide N): j and j(q^q) have coefficients in v   *)
(* and nonzero reductions, and the involution exchanges them.                *)
let X0NQ_JQ_RATIO_TWO_SIDED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
     (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 hh.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        hh = ring_div (modular_function_field_bar k0 hq (N * q))
               (modular_jnbar k0 hq q) (modular_jbar k0 hq)
        ==> hh IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(hh = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            hh IN w1 /\ ~(r1 hh = ring_0(x0_function_field_full kr N)) /\
            hh IN w2 /\ ~(r2 hh = ring_0(x0_function_field_full kr N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "hh")) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "rp1" (el 4 ths) THEN LABEL_TAC "rp2" (el 5 ths) THEN
    LABEL_TAC "ic" (el 6 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_J) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `q:num`]
    MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `kr:C ring`;
                 `res:B->C`; `q:num`]
    MODULAR_JBAR_JNBAR_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "ic" (fun th ->
    MP_TAC(SPEC `modular_jbar (k0:B ring) hq` th) THEN
    MP_TAC(SPEC `modular_jnbar (k0:B ring) hq q` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(modular_jq (kr:C ring) = ring_0(x0_function_field_full kr N)) /\
    ~(laurent_qexpand kr q (modular_jq kr) =
      ring_0(x0_function_field_full kr N))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`kr:C ring`; `q:num`; `ring_0 (kr:C ring)`]
      MODULAR_JQ_NOT_CONST) THEN
    MP_TAC(ISPEC `kr:C ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `fb = x0_function_field_full (kr:C ring) N` THEN
  (* the two ratios are units of the first ring *)
  SUBGOAL_THEN
   `ring_div FQ (modular_jnbar (k0:B ring) hq q) (modular_jbar k0 hq) IN
    w1 /\
    ~((r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool))
      (ring_div FQ (modular_jnbar k0 hq q) (modular_jbar k0 hq)) =
      ring_0 fb) /\
    ring_div FQ (modular_jbar k0 hq) (modular_jnbar k0 hq q) IN w1 /\
    ~(r1 (ring_div FQ (modular_jbar k0 hq) (modular_jnbar k0 hq q)) =
      ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `v:B->bool`;
      `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
      `laurent_const (kr:C ring) o (res:B->C)`;
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)`;
      `modular_jnbar (k0:B ring) hq q`; `modular_jbar (k0:B ring) hq`;
      `1`; `-- &1:int`] REGULAR_PROLONGATION_POW_MUL_ZPOW) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `v:B->bool`;
      `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
      `laurent_const (kr:C ring) o (res:B->C)`;
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)`;
      `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`;
      `1`; `-- &1:int`] REGULAR_PROLONGATION_POW_MUL_ZPOW) THEN
    ASM_SIMP_TAC[RING_POW_1_MUL_ZPOW_NEG1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the involution maps j / j(q^q) to j(q^q) / j *)
  SUBGOAL_THEN
   `atkin_lehner_bar (k0:B ring) hq N q
      (ring_div FQ (modular_jbar k0 hq) (modular_jnbar k0 hq q)) =
    ring_div FQ (modular_jnbar k0 hq q) (modular_jbar k0 hq)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM o
      CONJUNCT1) THEN
    REWRITE_TAC[ring_automorphism] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL
     [`FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `atkin_lehner_bar (k0:B ring) hq N q`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `atkin_lehner_bar (k0:B ring) hq N q`] FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `ring_div FQ (modular_jbar (k0:B ring) hq) (modular_jnbar k0 hq q)`]
   X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `ring_div FQ (modular_jnbar (k0:B ring) hq q) (modular_jbar k0 hq)`]
   CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The second divisor law for every unit of the second ring                  *)
(* ------------------------------------------------------------------------- *)

(* The variables of the frame of a prolongation tuple, for instantiations.   *)
let x0os_frame_vars =
 [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
  `m:B->bool`; `red:B->A`;
  `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
  `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`];;

let x0os_tuple_vars =
 x0os_frame_vars @
 [`kr:C ring`; `res:B->C`; `redbar:C->A`;
  `iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
  `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
  `r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)`;
  `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
  `r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)`];;

let X0NQ_DIVISOR_LAW_SND_ONE_SIDED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N) /\
       prolong_tuple_is_model
       k k0 hq q N v red sp kr (redbar,iota,(w1,r1),(w2,r2))
   ==> !f D u.
         f IN w2 /\ ~(r2 f = ring_0(x0_function_field_full kr N)) /\
         D IN group_carrier(free_abelian_group {W | curve_place
             (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
             k0) W}) /\ (!W. curve_place (k0,modular_function_field_bar k0
             hq (N * q)) (laurent_const k0) W ==> dest_frag D W = curve_ord
             (modular_function_field_bar k0 hq (N * q)) W f) /\
         curve_place (k,x0_function_field k N) (laurent_const k) u /\
             ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k
             q N u) = u)
         ==> dest_frag
              (frag_extend (frag_of o place_spec_reduce_snd k0 hq N q sp)
                (frag_extend
                  (\W. if place_spec_strict_snd k k0 hq N q sp W
                       then frag_of W else frag_0) D)) u =
             curve_ord (x0_function_field k N) u (iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [PROLONG_TUPLE_IS_MODEL]) THEN
  MP_TAC(SPECL x0os_frame_vars X0NQ_PLACE_SPECIALIZATION_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `un = laurent_coeffmap (rational_field,k0:B ring) hq
           (modular_unit_series q)` THEN
  MP_TAC(SPECL
   (x0os_tuple_vars @ [`un:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bas") THEN
  USE_THEN "bas" (fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 3 ths)) THEN
  ASM_CASES_TAC `is_affine_geom_place (k:A ring) N u` THENL
   [(* u affine: the compensator is the image of the unit *)
    MP_TAC(SPECL
     (x0os_tuple_vars @
      [`f:((1->num)->B)#((1->num)->B)->bool`;
       `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
       `atkin_lehner_bar (k0:B ring) hq N q un`])
     X0NQ_DIVISOR_LAW_SND_OF_COMPENSATOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      STRIP_TAC THEN
      MP_TAC(SPECL
       (x0os_frame_vars @
        [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
       X0NQ_REDUCE_AFFINE_IFF) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
      MP_TAC(SPECL
       (x0os_frame_vars @
        [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
       X0NQ_PLACE_DICHOTOMY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(SPECL
       (x0os_tuple_vars @
        [`un:((1->num)->B)#((1->num)->B)->bool`;
         `W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
       X0NQ_TUPLE_MODULAR_UNIT_ORD_REGULAR_J) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      MP_TAC(SPECL
       (x0os_tuple_vars @
        [`un:((1->num)->B)#((1->num)->B)->bool`;
         `u:(((1->num)->A)#((1->num)->A)->bool)->bool`])
       X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `N:num`; `q:num`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM) THEN
      ASM_REWRITE_TAC[]];
    (* u not affine: the compensator is the image of u j / j(q^q) *)
    REMOVE_THEN "bas" (K ALL_TAC) THEN
    ABBREV_TAC
     `vt = ring_div (modular_function_field_bar (k0:B ring) hq (N * q))
             (ring_mul (modular_function_field_bar k0 hq (N * q)) un
                (modular_jbar k0 hq))
             (modular_jnbar k0 hq q)` THEN
    MP_TAC(SPECL
     (x0os_tuple_vars @
      [`un:((1->num)->B)#((1->num)->B)->bool`;
       `vt:((1->num)->B)#((1->num)->B)->bool`])
     X0NQ_TUPLE_CUSP_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;8]) THEN
      LABEL_TAC "vval" (el 11 ths) THEN LABEL_TAC "vord" (el 12 ths)) THEN
    MP_TAC(SPECL
     (x0os_tuple_vars @
      [`f:((1->num)->B)#((1->num)->B)->bool`;
       `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
       `atkin_lehner_bar (k0:B ring) hq N q vt`])
     X0NQ_DIVISOR_LAW_SND_OF_COMPENSATOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      STRIP_TAC THEN
      MP_TAC(SPECL
       (x0os_frame_vars @
        [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
       X0NQ_REDUCE_AFFINE_IFF) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
      MP_TAC(SPECL
       (x0os_frame_vars @
        [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
       X0NQ_PLACE_DICHOTOMY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "vord" (MP_TAC o SPEC
       `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      MP_TAC(ISPECL
       [`k:A ring`; `N:num`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "vval" (MP_TAC o SPEC
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `x0_function_field (k:A ring) N`;
        `laurent_const (k:A ring)`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
               (((1->num)->A)#((1->num)->A)->bool))
         ((r1:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->C)#((1->num)->C)->bool)) vt)`]
       CURVE_ORD_EQ_0_OF_VALUE_ONE) THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `x0_function_field (k:A ring) N`;
        `laurent_const (k:A ring)`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The divisor laws of the modular unit                                      *)
(* ------------------------------------------------------------------------- *)

(* The unit u is vt * hh with vt = u j / j(q^q) and hh = j(q^q) / j. At a    *)
(* place y of X_0(N) over k where j has a pole, and for a filter p whose     *)
(* places over y have a pole of j or order zero of j and j(q^q): if the      *)
(* filtered image of the divisor of hh has at y the order of the first       *)
(* residue of hh, the same holds for u (vt adds zero on both sides).         *)
let X0NQ_UNIT_FILTER_IMAGE_SPLIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
     (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2
     (p:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool) un hh D dh y.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        un = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        hh = ring_div (modular_function_field_bar k0 hq (N * q))
               (modular_jnbar k0 hq q) (modular_jbar k0 hq) /\
        D IN group_carrier(free_abelian_group
              {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W}) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> dest_frag D W =
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W un) /\
        dh IN group_carrier(free_abelian_group
              {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W}) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> dest_frag dh W =
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W hh) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        curve_ord (x0_function_field k N) y (modular_jq k) < &0 /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             p W /\ place_spec_reduce_fst k0 hq N q sp W = y
             ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) < &0 \/
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) = &0 /\
                 curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jnbar k0 hq q) = &0) /\
        dest_frag
         (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp)
           (frag_extend (\W. if p W then frag_of W else frag_0) dh)) y =
        curve_ord (x0_function_field k N) y (iota(r1 hh))
        ==> dest_frag
             (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp)
               (frag_extend (\W. if p W then frag_of W else frag_0) D)) y =
            curve_ord (x0_function_field k N) y (iota(r1 un))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "un")) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "hh")) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "hi" (el 2 ths) THEN LABEL_TAC "rp1" (el 4 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [1;3;7;8])) THEN
  (* the unit, hh, and vt *)
  MP_TAC(SPECL
   (x0os_tuple_vars @ [`un:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;3;4])) THEN
  MP_TAC(SPECL
   (x0os_tuple_vars @ [`hh:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_JQ_RATIO_TWO_SIDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3])) THEN
  ABBREV_TAC
   `vt = ring_div (modular_function_field_bar (k0:B ring) hq (N * q))
           (ring_mul (modular_function_field_bar k0 hq (N * q)) un
              (modular_jbar k0 hq))
           (modular_jnbar k0 hq q)` THEN
  MP_TAC(SPECL
   (x0os_tuple_vars @
    [`un:((1->num)->B)#((1->num)->B)->bool`;
     `vt:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_TUPLE_CUSP_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;3;4]) THEN
    LABEL_TAC "vval" (el 11 ths) THEN LABEL_TAC "vord" (el 12 ths)) THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `fb = x0_function_field_full (kr:C ring) N` THEN
  (* the unit is the product vt * hh *)
  SUBGOAL_THEN
   `un = ring_mul (FQ:(((1->num)->B)#((1->num)->B)->bool)ring) vt hh`
  SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["vt"; "hh"] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FIELD_DIV_MUL_DIV_CANCEL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(hh = ring_0 (FQ:(((1->num)->B)#((1->num)->B)->bool)ring))` THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  (* the first residue of the product at y *)
  SUBGOAL_THEN
   `curve_ord (x0_function_field (k:A ring) N) y
      ((iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->C)#((1->num)->C)->bool))
        (ring_mul FQ vt hh))) =
    curve_ord (x0_function_field k N) y (iota (r1 hh))`
  SUBST1_TAC THENL
   [USE_THEN "rp1" (fun rp ->
      let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING rp) in
      MP_TAC(SPECL [`vt:((1->num)->B)#((1->num)->B)->bool`;
                    `hh:((1->num)->B)#((1->num)->B)->bool`] (el 11 ths)) THEN
      ASSUME_TAC(el 5 ths)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`fb:(((1->num)->C)#((1->num)->C)->bool)ring`; `k:A ring`;
      `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `iota:(((1->num)->C)#((1->num)->C)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)) vt`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)) hh`]
     CURVE_ORD_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "vval" (MP_TAC o SPEC
     `y:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->C)#((1->num)->C)->bool)) vt)`]
     CURVE_ORD_EQ_0_OF_VALUE_ONE) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `x0_function_field (k:A ring) N`;
        `laurent_const (k:A ring)`;
        `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_ADD_LID]];
    ALL_TAC] THEN
  (* the divisor of vt; the divisor of the unit is the sum of two *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `vt:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `dv:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`place_spec_reduce_fst (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `p:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`;
    `{W | curve_place
           (k0:B ring,FQ:(((1->num)->B)#((1->num)->B)->bool)ring)
           (laurent_const k0) W}`;
    `dv:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `&1:int`; `&1:int`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   FRAG_FILTER_IMAGE_COMBINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `vt:((1->num)->B)#((1->num)->B)->bool`;
      `hh:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`place_spec_reduce_fst (k0:B ring) hq N q
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `p:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`;
    `{W | curve_place
           (k0:B ring,FQ:(((1->num)->B)#((1->num)->B)->bool)ring)
           (laurent_const k0) W}`;
    `dv:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   FRAG_FILTER_IMAGE_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    REMOVE_THEN "dv" (MP_TAC o SPEC
     `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "vord" (MP_TAC o SPEC
     `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let X0NQ_MODULAR_UNIT_DIVISOR_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N) /\
       prolong_tuple_is_model k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
   f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ f =
       laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\ f
       IN w1
   ==> ?D. D IN group_carrier(free_abelian_group {W | curve_place
       (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
       /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W ==> dest_frag D W = curve_ord
       (modular_function_field_bar k0 hq (N * q)) W f) /\
           (!u. curve_place (k,x0_function_field k N) (laurent_const k) u
               /\ ~(frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N u) = u)
                ==> dest_frag
                     (frag_extend
                       (frag_of o place_spec_reduce_fst k0 hq N q sp)
                       (frag_extend
                         (\W. if place_spec_strict_fst k k0 hq N q sp W
                              then frag_of W else frag_0) D)) u =
                    curve_ord (x0_function_field k N) u (iota(r1 f))) /\
           (!c. curve_place (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) c /\ prolong_tuple_is_infty_side k k0 hq
               N q v red c
                ==> dest_frag
                     (frag_extend
                       (frag_of o place_spec_reduce_fst k0 hq N q sp)
                       (frag_extend
                         (\W. if prolong_tuple_is_infty_side k k0 hq N q v
                                   red W
                              then frag_of W else frag_0) D))
                     (place_spec_reduce_fst k0 hq N q sp c) =
                    curve_ord (x0_function_field k N)
                        (place_spec_reduce_fst k0 hq N q sp c) (iota(r1
                        f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "f")) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONG_TUPLE_IS_MODEL] th) in
    LABEL_TAC "law1" (el 0 ths) THEN LABEL_TAC "lawc" (el 2 ths)) THEN
  MP_TAC(SPECL x0os_frame_vars X0NQ_PLACE_SPECIALIZATION_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL
   (x0os_tuple_vars @ [`f:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  (* hh = j(q^q) / j, a unit of both rings; the divisors of f and of hh *)
  ABBREV_TAC
   `hh = ring_div (modular_function_field_bar (k0:B ring) hq (N * q))
           (modular_jnbar k0 hq q) (modular_jbar k0 hq)` THEN
  MP_TAC(SPECL
   (x0os_tuple_vars @ [`hh:((1->num)->B)#((1->num)->B)->bool`])
   X0NQ_JQ_RATIO_TWO_SIDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `hh:((1->num)->B)#((1->num)->B)->bool` th) THEN
    MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "D") (K ALL_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dh") (K ALL_TAC)))) THEN
  EXISTS_TAC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* the places that the square of Frobenius moves *)
    X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `is_affine_geom_place (k:A ring) N u` THENL
     [MP_TAC(SPECL
       (x0os_tuple_vars @
        [`f:((1->num)->B)#((1->num)->B)->bool`;
         `u:(((1->num)->A)#((1->num)->A)->bool)->bool`])
       X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL
         [`k:A ring`; `N:num`; `q:num`;
          `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
         X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`place_spec_reduce_fst (k0:B ring) hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
        `place_spec_strict_fst (k:A ring) (k0:B ring) hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
        `{W | curve_place
               (k0:B ring,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) W}`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       FRAG_FILTER_IMAGE_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
        STRIP_TAC THEN
        REMOVE_THEN "D" (MP_TAC o SPEC
         `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(SPECL
         (x0os_frame_vars @
          [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
         X0NQ_PLACE_DICHOTOMY) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        MP_TAC(SPECL
         (x0os_tuple_vars @
          [`f:((1->num)->B)#((1->num)->B)->bool`;
           `W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
         X0NQ_TUPLE_MODULAR_UNIT_ORD_REGULAR_J) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL
       [`k:A ring`; `N:num`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL
       (x0os_tuple_vars @
        [`place_spec_strict_fst (k:A ring) (k0:B ring) hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
         `f:((1->num)->B)#((1->num)->B)->bool`;
         `hh:((1->num)->B)#((1->num)->B)->bool`;
         `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
         `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
         `u:(((1->num)->A)#((1->num)->A)->bool)->bool`])
       X0NQ_UNIT_FILTER_IMAGE_SPLIT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
          STRIP_TAC THEN
          MP_TAC(SPECL
           (x0os_frame_vars @
            [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
           X0NQ_PLACE_DICHOTOMY) THEN
          ASM_REWRITE_TAC[];
          REMOVE_THEN "law1" (MP_TAC o SPECL
           [`hh:((1->num)->B)#((1->num)->B)->bool`;
            `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
            `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
           GEN_REWRITE_RULE I [PROLONG_TUPLE_DIVISOR_LAW_FST]) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN ACCEPT_TAC]];
    (* the places of the infinity side *)
    X_GEN_TAC `c:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `y = place_spec_reduce_fst (k0:B ring) hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) c` THEN
    MP_TAC(SPECL
     (x0os_frame_vars @ [`c:(((1->num)->B)#((1->num)->B)->bool)->bool`])
     X0NQ_REDUCE_AFFINE_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL
     (x0os_frame_vars @ [`c:(((1->num)->B)#((1->num)->B)->bool)->bool`])
     X0NQ_PLACE_DICHOTOMY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `prolong_tuple_is_infty_side (k:A ring) (k0:B ring) hq N q v red c` THEN
      REWRITE_TAC[PROLONG_TUPLE_IS_INFTY_SIDE] THEN SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     (x0os_tuple_vars @
      [`prolong_tuple_is_infty_side (k:A ring) (k0:B ring) hq N q v
         (red:B->A)`;
       `f:((1->num)->B)#((1->num)->B)->bool`;
       `hh:((1->num)->B)#((1->num)->B)->bool`;
       `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `y:(((1->num)->A)#((1->num)->A)->bool)->bool`])
     X0NQ_UNIT_FILTER_IMAGE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
        STRIP_TAC THEN
        MP_TAC(SPECL
         (x0os_frame_vars @
          [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`])
         X0NQ_PLACE_DICHOTOMY) THEN
        ASM_REWRITE_TAC[];
        REMOVE_THEN "lawc" (MP_TAC o SPECL
         [`hh:((1->num)->B)#((1->num)->B)->bool`;
          `dh:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
          `c:(((1->num)->B)#((1->num)->B)->bool)->bool`] o
         GEN_REWRITE_RULE I [PROLONG_TUPLE_CUSP_LAW_INFTY]) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

the_interface := mg_x0model_onesided_saved_interface;;
type_invention_error := mg_x0model_onesided_saved_tie;;
