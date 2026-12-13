(* ========================================================================= *)
(* GOOD REDUCTION OF X_0(N) AT A PRIME q NOT DIVIDING N: EVERY PLACE MAP     *)
(* THAT REDUCES DIVISORS IS A PLACE SPECIALIZATION AND A COVERING.           *)
(*                                                                           *)
(* Setting and notation as in FLT/mg_x0n_reduction.ml: k0, hq, v, m,         *)
(* red: v -> k, the function fields L = modular_function_field_bar k0 hq N   *)
(* and LB = x0_function_field k N, the Gauss ring W = modular_localized      *)
(* (k0,k) v red N with its reduction r, and a map sp of the places of L to   *)
(* the places of LB that reduces divisors.                                   *)
(*                                                                           *)
(* Contents.                                                                 *)
(*  1. X0N_PLACE_MAP_COVERING: with an absolute value of k0 whose unit ball  *)
(*     is v, the Gauss ring and sp form a covering with one component on all *)
(*     places. X0N_PLACE_MAP_SURJECTIVE: sp is onto the places of LB.        *)
(*  2. Values at places of degree 1 (three general lemmas); the integrality  *)
(*     of j over the constants and j(q^N) inside the two function fields.    *)
(*  3. The laws of a place specialization, each for every sp: the values and *)
(*     poles of j and j(q^N) (X0N_SPEC_D0_LAWS), the dictionaries at         *)
(*     infinity and at zero (X0N_SPEC_D7_INFTY, X0N_SPEC_D7_ZERO), principal *)
(*     divisors (X0N_SPEC_D5), the class map (X0N_SPEC_PIC0), the inertia    *)
(*     and Frobenius laws (X0N_SPEC_D6_INERTIA, X0N_SPEC_D6_FROBENIUS, from  *)
(*     X0N_PLACE_MAP_SEMILINEAR).                                            *)
(*  4. X0N_PLACE_SPECIALIZATION: sp is a place specialization (the two laws  *)
(*     on the Hecke correspondence at level N q come from                    *)
(*     FLT/mg_x0model_d1.ml and FLT/mg_x0model_d2.ml).                       *)
(*                                                                           *)
(* How the proofs go. The value laws are clause (e) of X0N_GAUSS_CHARTS with *)
(* the two halves of the integrality between j and j(q^N); the dictionary at *)
(* zero is the pointwise law at j / j(q^N)^N; the class map is               *)
(* CURVE_PIC0_MAP at the push forward by sp; the inertia and Frobenius laws  *)
(* are GOOD_REDUCTION_PLACE_MAP_SEMILINEAR with the action on coefficients   *)
(* (MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR).                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0n_laws_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0n_reduction.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one_good.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentsep.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_charts.ml";;
type_invention_error := false;;
needs "FLT/valuationtr14.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_d1.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_d2.ml";;

let mg_x0n_laws_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The covering with one chart: the Gauss ring with a place map that reduces *)
(* divisors, on all places of the curve over k0, is a covering with one      *)
(* component (the residue curve has the genus of the curve over k0, and      *)
(* every place of it has a coordinate).                                      *)
(* ------------------------------------------------------------------------- *)

let X0N_PLACE_MAP_COVERING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> curve_one_component_covering
              (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
              (v,abv) (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker av ub ty rd" THEN
  X0N_SETTING_TAC THEN
  MP_TAC(ISPECL
   (x0n_base_inst @
    [`sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`])
   X0N_PLACE_MAP_GENERAL_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gf")] THEN
  MP_TAC(ISPECL
   (x0n_gauss_inst @
    [`modular_jbar (k0:B ring) hq`;
     `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`])
   GOOD_REDUCTION_PLACE_MAP_LAWS) THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gf" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "co" o CONJUNCT2 o CONJUNCT2) THEN
  (* both function fields are finitely generated over their constants *)
  SUBGOAL_THEN
   `finitely_generated_extension
     (k0:B ring,modular_function_field_bar k0 hq N) (laurent_const k0)`
  (LABEL_TAC "fg") THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `modular_jbar (k0:B ring) hq` THEN
    USE_THEN "inv" (fun th ->
      REWRITE_TAC[el 1 (CONJUNCTS th); el 10 (CONJUNCTS th)]) THEN
    USE_THEN "fe" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tr")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `N:num`; `v:B->bool`; `red:B->A`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`] X0N_RESIDUE_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rf" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`]
   GOOD_REDUCTION_COVERING_ONE) THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ub" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "co" ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* A place map that reduces divisors is onto the places of the curve over    *)
(* k: over a place y take a coordinate z; the orders of z at the places over *)
(* y add up to the order 1 of its reduction at y, so there is such a place.  *)
(* ------------------------------------------------------------------------- *)

let X0N_PLACE_MAP_SURJECTIVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> !y. curve_place (k,x0_function_field k N) (laurent_const k) y
                ==> ?U. curve_place (k0,modular_function_field_bar k0 hq N)
                                    (laurent_const k0) U /\
                        sp U = y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty rd" THEN
  X0N_SETTING_TAC THEN
  MP_TAC(ISPECL
   (x0n_base_inst @
    [`sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`])
   X0N_PLACE_MAP_GENERAL_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gf")] THEN
  MP_TAC(ISPECL
   (x0n_base_inst @
    [`sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`])
   X0N_PLACE_MAP_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "co" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pd")] THEN
  MP_TAC(ISPECL
   (x0n_gauss_inst @
    [`sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`])
   REGULAR_PROLONGATION_PLACE_MAP_FIBRE_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pd" ACCEPT_TAC;
      USE_THEN "rp" ACCEPT_TAC;
      USE_THEN "gf" (ACCEPT_TAC o CONJUNCT2)];
    DISCH_THEN(LABEL_TAC "fs")] THEN
  X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  DISCH_THEN(LABEL_TAC "py") THEN
  USE_THEN "co" (MP_TAC o
    SPEC `y:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "py" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "zw") (CONJUNCTS_THEN2 (LABEL_TAC "zo")
     (K ALL_TAC)))) THEN
  USE_THEN "fs" (MP_TAC o SPECL
   [`z:((1->num)->B)#((1->num)->B)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "zw" ACCEPT_TAC;
      DISCH_THEN(fun th -> USE_THEN "zo" (MP_TAC o REWRITE_RULE[th])) THEN
      REWRITE_TAC[CURVE_ORD_0] THEN CONV_TAC INT_REDUCE_CONV;
      USE_THEN "rpl" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "py" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "zo" SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN
  DISCH_THEN(LABEL_TAC "ne") THEN
  SUBGOAL_THEN
   `{P | curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                     (laurent_const k0) P /\
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool)) P = y /\
         ~(curve_ord (modular_function_field_bar k0 hq N) P z = &0)} = {}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    USE_THEN "ne" (MP_TAC o
      SPEC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    CONV_TAC TAUT;
    REWRITE_TAC[ISUM_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV]);;
(* ------------------------------------------------------------------------- *)
(* At a place of degree 1: a function x with                                 *)
(* ord (x - a) > 0 is regular with value a; a regular function with value a  *)
(* that is not the constant a has ord (x - a) > 0.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_OF_ORD_SUB_CONST_POS = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        &0 < curve_ord l w (ring_sub l x (h a))
        ==> x IN w /\ curve_eval (k,l) h w x = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_SUB_CONST_POS THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `a:A`]
    CURVE_HAS_VALUE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_ORD_SUB_CONST_POS_OF_EVAL = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        x IN w /\ curve_eval (k,l) h w x = a /\ ~(x = h a)
        ==> &0 < curve_ord l w (ring_sub l x (h a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `a:A`]
    CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The value of a function at a place of degree 1, with the difference       *)
(* written as a vanishing difference.                                        *)
let CURVE_HAS_VALUE_EVAL_SUB = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        x IN ring_carrier l /\ a IN ring_carrier k
        ==> (x IN w /\
             (ring_sub l x (h a) = ring_0 l \/
              &0 < curve_ord l w (ring_sub l x (h a))) <=>
             x IN w /\ curve_eval (k,l) h w x = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `a:A`]
    CURVE_HAS_VALUE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;
(* ------------------------------------------------------------------------- *)
(* The other half of the integrality inside the two function fields: j is    *)
(* integral over the ring generated by the constants of v and j(q^N) in the  *)
(* function field over k0, and over k[j(q^N)] in the function field over k.  *)
(* ------------------------------------------------------------------------- *)

let X0N_JBAR_INTEGRAL_OVER_JNBAR = prove
 (`!(k0:B ring) (hq:real->B) N v.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v subring_of k0 /\ ~(N = 0)
        ==> integral_element
             (subring_generated (modular_function_field_bar k0 hq N)
               (IMAGE (laurent_const k0) v UNION {modular_jnbar k0 hq N}),
              modular_function_field_bar k0 hq N) I (modular_jbar k0 hq)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hh sv nz" THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq = modular_jq k0 /\
    modular_jnbar k0 hq N = laurent_qexpand k0 N (modular_jq k0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "jb") (LABEL_TAC "jn")) THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "jl")] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_JNBAR_IN_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "nl")] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [USE_THEN "fk" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lc" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `N:num`; `v:B->bool`]
    X0N_JQ_INTEGRAL_OVER_JQN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  USE_THEN "jn" (SUBST1_TAC o SYM) THEN USE_THEN "jb" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(LABEL_TAC "ie") THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  USE_THEN "jl" MP_TAC THEN USE_THEN "nl" MP_TAC THEN
  REWRITE_TAC[laurent_base_change] THEN
  DISCH_THEN(LABEL_TAC "n2") THEN DISCH_THEN(LABEL_TAC "j2") THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; x0n_bar_gens;
    `IMAGE (laurent_const (k0:B ring)) v UNION {modular_jnbar k0 hq N}`;
    `modular_jbar (k0:B ring) hq`]
   INTEGRAL_ELEMENT_IN_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "n2" ACCEPT_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
     [USE_THEN "sv" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [subring_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "lc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL [USE_THEN "j2" ACCEPT_TAC; USE_THEN "ie" ACCEPT_TAC]);;

let X0N_JQ_INTEGRAL_OVER_JQN_X0 = prove
 (`!(k:A ring) N.
        field k /\ ~(N = 0)
        ==> integral_element
             (subring_generated (x0_function_field k N)
               (IMAGE (laurent_const k) (ring_carrier k) UNION
                {laurent_qexpand k N (modular_jq k)}),
              x0_function_field k N) I (modular_jq k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk nz" THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ANTS_TAC THENL [USE_THEN "fk" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lc" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `ring_carrier (k:A ring)`]
    X0N_JQ_INTEGRAL_OVER_JQN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    DISCH_THEN(LABEL_TAC "ie" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [USE_THEN "fk" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQN_IN_X0_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[x0_function_field] THEN
  DISCH_THEN(LABEL_TAC "n2") THEN DISCH_THEN(LABEL_TAC "j2") THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {laurent_qexpand k N (modular_jq (k:A ring))}`;
    `modular_jq (k:A ring)`]
   INTEGRAL_ELEMENT_IN_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "n2" ACCEPT_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [USE_THEN "lc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL [USE_THEN "j2" ACCEPT_TAC; USE_THEN "ie" ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* The standing facts for the laws of a place map, for a goal whose          *)
(* assumptions hold the thirteen hypotheses (labels fk0 ac alg pq nz qn vl   *)
(* fk hr im ker ty dv): the labels of X0N_SETTING_TAC and "b6" the two       *)
(* charts with the place map; "po" "pw" "co" the laws of the place map;      *)
(* "fx" "lh" "kc" "dk" the function field over k as a curve whose places     *)
(* have degree 1; "c0" "d0" the same over k0; "rv" the values of the         *)
(* reduction on the generators; "jL" "nL" j and j(q^N) in the function field *)
(* over k0, "jB" "nB" in the one over k; "nq" "nn": j and j(q^N) over k are  *)
(* no constants.                                                             *)
(* ------------------------------------------------------------------------- *)

let x0n_sp =
 `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;;

let (X0N_LAWS_TAC:tactic) =
  MP_TAC(ISPECL (x0n_base_inst @ [x0n_sp]) X0N_GAUSS_CHARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "b6")] THEN
  MP_TAC(ISPECL (x0n_base_inst @ [x0n_sp]) X0N_PLACE_MAP_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "po")
   (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "co"))) THEN
  X0N_SETTING_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fx")] THEN
  USE_THEN "fx" (LABEL_TAC "lh" o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  USE_THEN "set" (fun th -> LABEL_TAC "c0" (el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_CURVE_OVER_PERFECT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    DISCH_THEN(LABEL_TAC "kc")] THEN
  SUBGOAL_THEN
   `!y. curve_place (k,x0_function_field k N) (laurent_const k) y
        ==> curve_place_degree (k:A ring,x0_function_field k N)
                               (laurent_const k) y = 1`
  (LABEL_TAC "dk") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "kc" (MP_TAC o CONJUNCT2 o MATCH_MP CURVE_OVER_IMP) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U
        ==> curve_place_degree (k0:B ring,modular_function_field_bar k0 hq N)
                               (laurent_const k0) U = 1`
  (LABEL_TAC "d0") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "c0" (MP_TAC o CONJUNCT2 o MATCH_MP CURVE_OVER_IMP) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`;
                 `red:B->A`] MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "rv")] THEN
  USE_THEN "inv" (fun th -> LABEL_TAC "jL" (el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_JNBAR_IN_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM modular_function_field_bar] THEN
  DISCH_THEN(LABEL_TAC "nL") THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [USE_THEN "fk" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "jB")] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQN_IN_X0_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "nB")] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> ~(modular_jq (k:A ring) = laurent_const k c)`
  (LABEL_TAC "nq") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x0_function_field (k:A ring) N`] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> ~(laurent_qexpand k N (modular_jq (k:A ring)) =
              laurent_const k c)`
  (LABEL_TAC "nn") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_field (k:A ring)`] THEN
    ASM_SIMP_TAC[LAURENT_CONST_FIELD_EXTENSION;
                 LAURENT_QEXPAND_MODULAR_JQ_TRANSCENDENTAL_FIELD];
    ALL_TAC];;
(* ------------------------------------------------------------------------- *)
(* The four laws on values and poles of j and j(q^N). Where j (resp. j(q^N)) *)
(* has the value a of v at w, its reduction has the value red a at sp w;     *)
(* where it has no value in v, its reduction has a pole. (For j this is the  *)
(* pole law and the value law of the finite chart; for j(q^N): j is integral *)
(* over v[j(q^N)], so j has a value in v where j(q^N) has one, and j over k  *)
(* is integral over k[j(q^N)], so j(q^N) has a pole where j has one.)        *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D0_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d0_j k k0 hq N v red sp /\
            place_spec_d0_j_pole k k0 hq N v sp /\
            place_spec_d0_jn k k0 hq N v red sp /\
            place_spec_d0_jn_pole k k0 hq N v sp`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_LAWS_TAC THEN
  (* where x of the finite chart has ord (x - a) > 0 at w and j is regular   *)
  (* at sp w, the reduction of x has ord (r x - red a) > 0 at sp w           *)
  SUBGOAL_THEN
   `!w x a. curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                        (laurent_const k0) w /\
            a IN v /\ x IN x0n_chart_fin k0 hq N v /\
            modular_jq (k:A ring) IN sp w /\
            &0 < curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N) x
                             (laurent_const k0 a)) /\
            (!c. c IN ring_carrier k
                 ==> ~(modular_red_loc_hom (k0,k) v red N x =
                       laurent_const k c))
            ==> &0 < curve_ord (x0_function_field k N) (sp w)
                       (ring_sub (x0_function_field k N)
                          (modular_red_loc_hom (k0,k) v red N x)
                          (laurent_const k (red a)))`
  (LABEL_TAC "core") THENL
   [MAP_EVERY X_GEN_TAC
     [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `x:((1->num)->B)#((1->num)->B)->bool`; `a:B`] THEN
    INTRO_TAC "pl av xc jin or nc" THEN
    USE_THEN "b6" (fun th -> MP_TAC(SPEC
      `x:((1->num)->B)#((1->num)->B)->bool` (el 0 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL
     [DISJ1_TAC THEN USE_THEN "xc" ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw") (LABEL_TAC "rx"))] THEN
    USE_THEN "wl" (fun th -> USE_THEN "xw" (LABEL_TAC "xl" o
      MATCH_MP (GEN_REWRITE_RULE I [SUBSET] th))) THEN
    USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k0 /\ (red:B->A) a IN ring_carrier k`
    (CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "ra")) THENL
     [CONJ_TAC THENL
       [USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        USE_THEN "av" ACCEPT_TAC;
        USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        USE_THEN "av" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "b6" (fun th -> MP_TAC(SPECL
     [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `x:((1->num)->B)#((1->num)->B)->bool`] (el 9 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; DISJ1_TAC] THEN
      CONJ_TAC THENL [USE_THEN "xc" ACCEPT_TAC; USE_THEN "jin" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "e3") (LABEL_TAC "e4")))) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `x:((1->num)->B)#((1->num)->B)->bool`; `a:B`]
     CURVE_EVAL_OF_ORD_SUB_CONST_POS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fe" ACCEPT_TAC; USE_THEN "pl" ACCEPT_TAC;
        USE_THEN "d0" MATCH_MP_TAC THEN USE_THEN "pl" ACCEPT_TAC;
        USE_THEN "xl" ACCEPT_TAC; USE_THEN "ak" ACCEPT_TAC;
        USE_THEN "or" ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "ea" o CONJUNCT2)] THEN
    MATCH_MP_TAC CURVE_ORD_SUB_CONST_POS_OF_EVAL THEN
    EXISTS_TAC `k:A ring` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "fx" ACCEPT_TAC; USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "dk" MATCH_MP_TAC THEN USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "rx" ACCEPT_TAC; USE_THEN "ra" ACCEPT_TAC;
      USE_THEN "e3" ACCEPT_TAC;
      USE_THEN "e4" SUBST1_TAC THEN USE_THEN "ea" SUBST1_TAC THEN REFL_TAC;
      USE_THEN "nc" MATCH_MP_TAC THEN USE_THEN "ra" ACCEPT_TAC];
    ALL_TAC] THEN
  (* j(q^N) over k0 is no constant *)
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> ~(modular_jnbar (k0:B ring) hq N = laurent_const k0 c)`
  (LABEL_TAC "n0") THENL
   [SUBGOAL_THEN
     `modular_jnbar (k0:B ring) hq N = laurent_qexpand k0 N (modular_jq k0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JNBAR; MODULAR_JQ_COEFFMAP_QEXPAND;
                   FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k0:B ring`; `laurent_field (k0:B ring)`] THEN
    ASM_SIMP_TAC[LAURENT_CONST_FIELD_EXTENSION;
                 LAURENT_QEXPAND_MODULAR_JQ_TRANSCENDENTAL_FIELD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the value law of j *)
    REWRITE_TAC[place_spec_d0_j] THEN
    MAP_EVERY X_GEN_TAC
     [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `a:B`] THEN
    INTRO_TAC "pl av or" THEN
    USE_THEN "rv" (fun th -> SUBST1_TAC(SYM(el 2 (CONJUNCTS th)))) THEN
    USE_THEN "core" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pl" ACCEPT_TAC; USE_THEN "av" ACCEPT_TAC;
      USE_THEN "b6" (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)));
      USE_THEN "po" (fun th -> USE_THEN "pl" (SUBST1_TAC o MATCH_MP th)) THEN
      EXISTS_TAC `a:B` THEN
      CONJ_TAC THENL [USE_THEN "av" ACCEPT_TAC; USE_THEN "or" ACCEPT_TAC];
      USE_THEN "or" ACCEPT_TAC;
      USE_THEN "rv" (fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
      USE_THEN "nq" ACCEPT_TAC];
    (* the pole law of j *)
    REWRITE_TAC[place_spec_d0_j_pole] THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    INTRO_TAC "pl na" THEN
    USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
      `modular_jq (k:A ring)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "ps" ACCEPT_TAC; USE_THEN "jB" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "po" (fun th -> USE_THEN "pl" (SUBST1_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN
     `~(?a. a IN v /\
            &0 < curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jbar (k0:B ring) hq) (laurent_const k0 a)))`
    (LABEL_TAC "ne") THENL
     [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`;
                  INT_NOT_LT] THEN
      USE_THEN "na" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "ne" (fun th -> REWRITE_TAC[th; INT_NOT_LE]);
    (* the value law of j(q^N) *)
    REWRITE_TAC[place_spec_d0_jn] THEN
    MAP_EVERY X_GEN_TAC
     [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `a:B`] THEN
    INTRO_TAC "pl av or" THEN
    USE_THEN "rv" (fun th -> SUBST1_TAC(SYM(el 3 (CONJUNCTS th)))) THEN
    USE_THEN "core" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pl" ACCEPT_TAC; USE_THEN "av" ACCEPT_TAC;
      USE_THEN "b6" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS th)));
      (* j has a value in v at w, being integral over v[j(q^N)] *)
      USE_THEN "po" (fun th -> USE_THEN "pl" (SUBST1_TAC o MATCH_MP th)) THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`; `v:B->bool`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jbar (k0:B ring) hq`]
       CURVE_PLACE_VALUE_IN_VALUATION_ORD) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "fe" ACCEPT_TAC; USE_THEN "vs" ACCEPT_TAC;
          USE_THEN "pl" ACCEPT_TAC;
          USE_THEN "inv" (fun th -> ACCEPT_TAC(el 0 (CONJUNCTS th)))];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
        `modular_jnbar (k0:B ring) hq N`; `a:B`;
        `modular_jbar (k0:B ring) hq`]
       CURVE_INTEGRAL_ADJOIN_EXISTS_SUB_NONUNIT) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fe" ACCEPT_TAC; USE_THEN "ac" ACCEPT_TAC;
        USE_THEN "c0" ACCEPT_TAC; USE_THEN "pl" ACCEPT_TAC;
        USE_THEN "vs" ACCEPT_TAC; USE_THEN "nL" ACCEPT_TAC;
        MATCH_MP_TAC X0N_JBAR_INTEGRAL_OVER_JNBAR THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "hh" ACCEPT_TAC;
          USE_THEN "sv" ACCEPT_TAC; USE_THEN "nz" ACCEPT_TAC];
        USE_THEN "av" ACCEPT_TAC; USE_THEN "or" ACCEPT_TAC];
      USE_THEN "or" ACCEPT_TAC;
      USE_THEN "rv" (fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
      USE_THEN "nn" ACCEPT_TAC];
    (* the pole law of j(q^N) *)
    REWRITE_TAC[place_spec_d0_jn_pole] THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    INTRO_TAC "pl na" THEN
    USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
    SUBGOAL_THEN
     `~(laurent_qexpand k N (modular_jq (k:A ring)) IN
        sp (w:(((1->num)->B)#((1->num)->B)->bool)->bool))`
    (LABEL_TAC "nj") THENL
     [DISCH_THEN(LABEL_TAC "ni") THEN
      (* j is integral over k[j(q^N)]: it is regular at sp w *)
      SUBGOAL_THEN
       `modular_jq (k:A ring) IN
        sp (w:(((1->num)->B)#((1->num)->B)->bool)->bool)`
      (LABEL_TAC "jin") THENL
       [MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_OVER_SUBSET THEN
        MAP_EVERY EXISTS_TAC
         [`x0_function_field (k:A ring) N`;
          `IMAGE (laurent_const k) (ring_carrier k) UNION
           {laurent_qexpand k N (modular_jq (k:A ring))}`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "ps" (ACCEPT_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [curve_place]);
          REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
          CONJ_TAC THENL [ALL_TAC; USE_THEN "ni" ACCEPT_TAC] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          USE_THEN "ps" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
            GEN_REWRITE_RULE I [curve_place]);
          MATCH_MP_TAC X0N_JQ_INTEGRAL_OVER_JQN_X0 THEN
          CONJ_TAC THENL [USE_THEN "fk" ACCEPT_TAC; USE_THEN "nz" ACCEPT_TAC]];
        ALL_TAC] THEN
      (* so j(q^N) has a value in v at w, against the hypothesis *)
      USE_THEN "b6" (fun th -> MP_TAC(SPECL
       [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jnbar (k0:B ring) hq N`] (el 9 (CONJUNCTS th)))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; DISJ1_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "b6" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS th)));
          USE_THEN "jin" ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1")
       (CONJUNCTS_THEN2 (LABEL_TAC "f2") (K ALL_TAC))) THEN
      USE_THEN "vk" (fun th -> USE_THEN "f2" (LABEL_TAC "f3" o
        MATCH_MP (GEN_REWRITE_RULE I [SUBSET] th))) THEN
      USE_THEN "na" (MP_TAC o SPEC
       `curve_eval (k0:B ring,modular_function_field_bar k0 hq N)
                   (laurent_const k0)
                   (w:(((1->num)->B)#((1->num)->B)->bool)->bool)
                   (modular_jnbar k0 hq N)`) THEN
      ANTS_TAC THENL [USE_THEN "f2" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(INT_ARITH `&0 < (x:int) ==> x <= &0 ==> F`) THEN
      MATCH_MP_TAC CURVE_ORD_SUB_CONST_POS_OF_EVAL THEN
      EXISTS_TAC `k0:B ring` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fe" ACCEPT_TAC; USE_THEN "pl" ACCEPT_TAC;
        USE_THEN "d0" MATCH_MP_TAC THEN USE_THEN "pl" ACCEPT_TAC;
        USE_THEN "nL" ACCEPT_TAC; USE_THEN "f3" ACCEPT_TAC;
        USE_THEN "f1" ACCEPT_TAC; REFL_TAC;
        USE_THEN "n0" MATCH_MP_TAC THEN USE_THEN "f3" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
      `laurent_qexpand k N (modular_jq (k:A ring))`]
     CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "ps" ACCEPT_TAC; USE_THEN "nB" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "nj" (fun th -> REWRITE_TAC[th; INT_NOT_LE])]);;
(* ------------------------------------------------------------------------- *)
(* The dictionary at infinity. At a place w where j has no value in v and    *)
(* j(q^N) / j^N has the value t of v, the reduction j(q^N) / j^N over k has  *)
(* the value red t at sp w. (j(q^N) / j^N lies in the chart at infinity.)    *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D7_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d7_dict_infty k k0 hq N v red sp`,
  let e =
   `ring_mul (laurent_field k0) (modular_jnbar (k0:B ring) hq N)
      (ring_pow (laurent_field k0)
         (ring_inv (laurent_field k0) (modular_jbar k0 hq)) N)`
  and wv = `w:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_LAWS_TAC THEN
  REWRITE_TAC[place_spec_d7_dict_infty] THEN
  MAP_EVERY X_GEN_TAC [wv; `t:B`] THEN
  INTRO_TAC "pl tv ew na ht" THEN
  USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
  (* the two quotients as products with powers of the inverse *)
  SUBGOAL_THEN
   `ring_div (modular_function_field_bar k0 hq N) (modular_jnbar k0 hq N)
      (ring_pow (modular_function_field_bar k0 hq N)
         (modular_jbar k0 hq) N) =
    ring_mul (laurent_field k0) (modular_jnbar (k0:B ring) hq N)
      (ring_pow (laurent_field k0)
         (ring_inv (laurent_field k0) (modular_jbar k0 hq)) N)`
  (LABEL_TAC "q0") THENL
   [REWRITE_TAC[ring_div] THEN
    USE_THEN "jL" (fun th -> SIMP_TAC[th; RING_INV_POW]) THEN
    REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS] THEN
    USE_THEN "ij" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (x0_function_field k N) (laurent_qexpand k N (modular_jq k))
      (ring_pow (x0_function_field k N) (modular_jq k) N) =
    ring_mul (laurent_field k) (laurent_qexpand k N (modular_jq (k:A ring)))
      (ring_pow (laurent_field k)
         (ring_inv (laurent_field k) (modular_jq k)) N)`
  (LABEL_TAC "q1") THENL
   [REWRITE_TAC[ring_div] THEN
    USE_THEN "jB" (fun th -> SIMP_TAC[th; RING_INV_POW]) THEN
    REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS] THEN
    USE_THEN "ik" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "q0" (fun th ->
    USE_THEN "ht" (LABEL_TAC "h2" o REWRITE_RULE[th])) THEN
  USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rv" (fun th -> SUBST1_TAC(SYM(el 5 (CONJUNCTS th)))) THEN
  (* j is not regular at sp w *)
  SUBGOAL_THEN
   `~(modular_jq (k:A ring) IN
      sp (w:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  (LABEL_TAC "nj") THENL
   [USE_THEN "po" (fun th -> USE_THEN "pl" (SUBST1_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`;
                INT_NOT_LT] THEN
    USE_THEN "na" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the quotient lies in the Gauss ring and in the function fields *)
  USE_THEN "b6" (fun th -> MP_TAC(SPEC e (el 0 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL
   [DISJ2_TAC THEN USE_THEN "b6" (fun th -> ACCEPT_TAC(el 4 (CONJUNCTS th)));
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw") (LABEL_TAC "rx"))] THEN
  USE_THEN "wl" (fun th -> USE_THEN "xw" (LABEL_TAC "xl" o
    MATCH_MP (GEN_REWRITE_RULE I [SUBSET] th))) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier k0 /\ (red:B->A) t IN ring_carrier k`
  (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "rt")) THENL
   [CONJ_TAC THENL
     [USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "tv" ACCEPT_TAC;
      USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "tv" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the values, by the chart at infinity *)
  USE_THEN "b6" (fun th -> MP_TAC(SPECL [wv; e] (el 9 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; DISJ2_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "b6" (fun th -> ACCEPT_TAC(el 4 (CONJUNCTS th)));
      USE_THEN "nj" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "g3") (LABEL_TAC "g4")))) THEN
  (* the value at w is t *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; wv; e; `t:B`]
   CURVE_HAS_VALUE_EVAL_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC; USE_THEN "pl" ACCEPT_TAC;
      USE_THEN "d0" MATCH_MP_TAC THEN USE_THEN "pl" ACCEPT_TAC;
      USE_THEN "xl" ACCEPT_TAC; USE_THEN "tk" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h2" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "et") THEN
  (* the value at sp w is red t *)
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    mk_comb(x0n_sp,wv);
    mk_comb(`modular_red_loc_hom (k0:B ring,k:A ring) v red N`,e);
    `(red:B->A) t`]
   CURVE_HAS_VALUE_EVAL_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fx" ACCEPT_TAC; USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "dk" MATCH_MP_TAC THEN USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "rx" ACCEPT_TAC; USE_THEN "rt" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "g4" SUBST1_TAC THEN USE_THEN "et" SUBST1_TAC THEN REFL_TAC);;
(* ------------------------------------------------------------------------- *)
(* Two tools for the dictionary at zero: a valuation ring of the function    *)
(* field over k0 holds what is integral over a subset of it; j / j(q^N)^N is *)
(* integral over the ring generated by the constants of v and 1 / j(q^N).    *)
(* ------------------------------------------------------------------------- *)

let X0N_INTEGRAL_IN_VALUATION_SUBRING = prove
 (`!(k0:B ring) (hq:real->B) N s w x.
        valuation_subring (modular_function_field_bar k0 hq N) w /\
        s SUBSET w /\
        x IN ring_carrier(modular_function_field_bar k0 hq N) /\
        integral_element
         (subring_generated (laurent_field k0) s,laurent_field k0) I x
        ==> x IN w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  MATCH_ACCEPT_TAC VALUATION_SUBRING_INTEGRAL_OVER_GENERATED);;

let X0N_JBAR_QUOTIENT_INTEGRAL = prove
 (`!(k0:B ring) (hq:real->B) N v.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v subring_of k0 /\ ~(N = 0)
        ==> integral_element
             (subring_generated (laurent_field k0)
               (IMAGE (laurent_const k0) v UNION
                {ring_inv (laurent_field k0) (modular_jnbar k0 hq N)}),
              laurent_field k0) I
             (ring_mul (laurent_field k0) (modular_jbar k0 hq)
                (ring_pow (laurent_field k0)
                   (ring_inv (laurent_field k0) (modular_jnbar k0 hq N)) N))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hh sv nz" THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq = modular_jq k0 /\
    modular_jnbar k0 hq N = laurent_qexpand k0 N (modular_jq k0)`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N:num`; `v:B->bool`]
    X0N_JQ_INTEGRAL_OVER_JQN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary at zero. At a place w where j(q^N) has no value in v and   *)
(* j / j(q^N)^N has the value t of v, the reduction j / j(q^N)^N over k has  *)
(* the value red t at sp w. (1 / j(q^N) lies in the Gauss ring, since the    *)
(* reduction of j(q^N) is not 0, and so does the quotient; the quotient is   *)
(* regular at every place U over sp w: 1 / j(q^N) is regular there, or else  *)
(* j(q^N) would vanish at U and its reduction at sp w, where it has a pole;  *)
(* then the pointwise law.)                                                  *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D7_ZERO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d7_dict_zero k k0 hq N v red sp`,
  let jn = `modular_jnbar (k0:B ring) hq N`
  and jb = `modular_jbar (k0:B ring) hq`
  and iF = `ring_inv (laurent_field k0) (modular_jnbar (k0:B ring) hq N)`
  and wv = `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and uv = `U:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and lb = `x0_function_field (k:A ring) N`
  and lc = `laurent_const (k:A ring)`
  and jnq = `laurent_qexpand k N (modular_jq (k:A ring))` in
  let pF = mk_comb(mk_comb(`ring_pow (laurent_field (k0:B ring))`,iF),
                   `N:num`) in
  let e = mk_comb(mk_comb(`ring_mul (laurent_field (k0:B ring))`,jb),pF)
  and rr = `modular_red_loc_hom (k0:B ring,k:A ring) v red N` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" (LABEL_TAC "d0l" o MATCH_MP X0N_SPEC_D0_LAWS) THEN
  USE_THEN "hyp" MP_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_LAWS_TAC THEN
  USE_THEN "fe" (LABEL_TAC "l0" o MATCH_MP RING_HOMOMORPHISM_0 o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  USE_THEN "lh" (LABEL_TAC "l1" o MATCH_MP RING_HOMOMORPHISM_0) THEN
  (* j(q^N) and its inverse in the Gauss ring *)
  USE_THEN "b6" (fun th -> MP_TAC(SPEC jn (el 0 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL
   [DISJ1_TAC THEN USE_THEN "b6" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS th)));
    DISCH_THEN(LABEL_TAC "nw" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand k N (modular_jq (k:A ring)) =
      ring_0 (x0_function_field k N))`
  (LABEL_TAC "z0") THENL
   [USE_THEN "l1" (SUBST1_TAC o SYM) THEN
    USE_THEN "nn" MATCH_MP_TAC THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  USE_THEN "rp" (MP_TAC o SPEC jn o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  ANTS_TAC THENL [USE_THEN "nw" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rv" (fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
  USE_THEN "z0" (fun th -> REWRITE_TAC[th; DE_MORGAN_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u0") (LABEL_TAC "u1")) THEN
  (* the inverses in the function fields are those of the series fields *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; jn]
    MODULAR_FUNCTION_FIELD_BAR_RING_INV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "nL" ACCEPT_TAC;
      USE_THEN "u0" MP_TAC THEN
      REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS]];
    DISCH_THEN(LABEL_TAC "i0")] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; jnq] X0_FUNCTION_FIELD_RING_INV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fk" ACCEPT_TAC; USE_THEN "nB" ACCEPT_TAC;
      USE_THEN "z0" MP_TAC THEN REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS]];
    DISCH_THEN(LABEL_TAC "i1")] THEN
  USE_THEN "i0" (fun th -> USE_THEN "u1" (LABEL_TAC "u2" o
    REWRITE_RULE[th])) THEN
  (* the reduction is multiplicative on the Gauss ring *)
  MP_TAC(ISPECL x0n_gauss_inst CHART_FIBRE_REGPRO_RING) THEN
  ANTS_TAC THENL [USE_THEN "rp" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS;
              X0_FUNCTION_FIELD_RING_OPS] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "r1" (el 7 (CONJUNCTS th)) THEN
    LABEL_TAC "rm" (el 11 (CONJUNCTS th)) THEN
    LABEL_TAC "rq" (el 12 (CONJUNCTS th))) THEN
  (* the reduction of 1 / j(q^N) is 1 / j(q^N) *)
  SUBGOAL_THEN
   (mk_eq(mk_comb(rr,iF),
          `ring_inv (laurent_field k)
                    (laurent_qexpand k N (modular_jq (k:A ring)))`))
  (LABEL_TAC "ri") THENL
   [USE_THEN "i1" (SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "nB" ACCEPT_TAC;
      USE_THEN "rw" MATCH_MP_TAC THEN USE_THEN "u2" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS] THEN
    USE_THEN "rm" (MP_TAC o SPECL [jn; iF]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "nw" ACCEPT_TAC; USE_THEN "u2" ACCEPT_TAC];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`laurent_field (k0:B ring)`; jn] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[LAURENT_FIELD];
        USE_THEN "lF" MATCH_MP_TAC THEN USE_THEN "nL" ACCEPT_TAC;
        USE_THEN "u0" MP_TAC THEN
        REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "r1" SUBST1_TAC THEN
    USE_THEN "rv" (fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the quotient j / j(q^N)^N in the Gauss ring, and its reduction *)
  USE_THEN "rq" (MP_TAC o SPECL [iF; `N:num`]) THEN
  ANTS_TAC THENL [USE_THEN "u2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THEN
  USE_THEN "rm" (MP_TAC o SPECL [jb; pF]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "jw" ACCEPT_TAC; USE_THEN "p1" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "p2" SUBST1_TAC THEN USE_THEN "ri" SUBST1_TAC THEN
  USE_THEN "rj" SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ew0") (LABEL_TAC "re")) THEN
  USE_THEN "wl" (fun th -> USE_THEN "ew0" (LABEL_TAC "el" o
    MATCH_MP (GEN_REWRITE_RULE I [SUBSET] th))) THEN
  REWRITE_TAC[place_spec_d7_dict_zero] THEN
  MAP_EVERY X_GEN_TAC [wv; `t:B`] THEN
  INTRO_TAC "pl tv ew na ht" THEN
  USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
  (* the two quotients as products with powers of the inverse *)
  SUBGOAL_THEN
   (mk_eq(`ring_div (modular_function_field_bar k0 hq N)
             (modular_jbar (k0:B ring) hq)
             (ring_pow (modular_function_field_bar k0 hq N)
                (modular_jnbar k0 hq N) N)`,e))
  (LABEL_TAC "q0") THENL
   [REWRITE_TAC[ring_div] THEN
    USE_THEN "nL" (fun th -> SIMP_TAC[th; RING_INV_POW]) THEN
    USE_THEN "i0" (fun th ->
      REWRITE_TAC[th; MODULAR_FUNCTION_FIELD_BAR_RING_OPS]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (x0_function_field k N) (modular_jq (k:A ring))
      (ring_pow (x0_function_field k N)
         (laurent_qexpand k N (modular_jq k)) N) =
    ring_mul (laurent_field k) (modular_jq k)
      (ring_pow (laurent_field k)
         (ring_inv (laurent_field k)
                   (laurent_qexpand k N (modular_jq k))) N)`
  (LABEL_TAC "q1") THENL
   [REWRITE_TAC[ring_div] THEN
    USE_THEN "nB" (fun th -> SIMP_TAC[th; RING_INV_POW]) THEN
    USE_THEN "i1" (fun th -> REWRITE_TAC[th; X0_FUNCTION_FIELD_RING_OPS]);
    ALL_TAC] THEN
  USE_THEN "q0" (fun th ->
    USE_THEN "ht" (LABEL_TAC "h2" o REWRITE_RULE[th]) THEN
    USE_THEN "ew" (LABEL_TAC "g1" o REWRITE_RULE[th])) THEN
  USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "re" (SUBST1_TAC o SYM) THEN
  (* j(q^N) over k has a pole at sp w *)
  SUBGOAL_THEN
   `~(laurent_qexpand k N (modular_jq (k:A ring)) IN
      sp (w:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  (LABEL_TAC "nj") THENL
   [MP_TAC(ISPECL [`k:A ring`; lb; lc; mk_comb(x0n_sp,wv); jnq]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "ps" ACCEPT_TAC; USE_THEN "nB" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_NOT_LE] THEN
    USE_THEN "d0l" (MP_TAC o SPEC wv o
      REWRITE_RULE[place_spec_d0_jn_pole] o el 3 o CONJUNCTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; USE_THEN "na" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the quotient is regular at every place over sp w *)
  SUBGOAL_THEN
   (mk_forall(uv,mk_imp(mk_conj(
      `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                   (laurent_const k0)
                   (U:(((1->num)->B)#((1->num)->B)->bool)->bool)`,
      mk_eq(mk_comb(x0n_sp,uv),mk_comb(x0n_sp,wv))),
     mk_comb(mk_comb(`(IN):(((1->num)->B)#((1->num)->B)->bool)->
                      ((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`,
                     e),uv))))
  (LABEL_TAC "reg") THENL
   [X_GEN_TAC uv THEN INTRO_TAC "pu su" THEN
    USE_THEN "ty" (fun th -> USE_THEN "pu" (LABEL_TAC "pv" o MATCH_MP th)) THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`(IN):(((1->num)->B)#((1->num)->B)->bool)->
                       ((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`,
                      iF),uv))
    (LABEL_TAC "iu") THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(LABEL_TAC "ni") THEN
      (* otherwise j(q^N) is a nonunit of U *)
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`; uv; iF]
       CURVE_PLACE_INV_MEM_OF_NOT_MEM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "pu" ACCEPT_TAC;
          USE_THEN "wl" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
          USE_THEN "u2" ACCEPT_TAC;
          USE_THEN "ni" ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "i0" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq N`; jn]
        RING_INV_INV) THEN
      ANTS_TAC THENL
       [USE_THEN "fl" (fun th -> REWRITE_TAC[MATCH_MP FIELD_UNIT th]) THEN
        CONJ_TAC THENL [USE_THEN "nL" ACCEPT_TAC; USE_THEN "u0" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(LABEL_TAC "nu") THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`; uv; jn]
       CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "pu" ACCEPT_TAC; USE_THEN "nL" ACCEPT_TAC;
          USE_THEN "u0" ACCEPT_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "nu" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "i0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ni" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(LABEL_TAC "op") THEN
      (* so j(q^N) has the value 0 at U and its reduction a value at sp U *)
      USE_THEN "d0l" (fun dl -> USE_THEN "l0" (fun l0 ->
        USE_THEN "nL" (fun nl -> MP_TAC(SIMP_RULE[nl; RING_SUB_RZERO]
         (REWRITE_RULE[l0] (SPECL [uv; `ring_0 k0:B`]
           (REWRITE_RULE[place_spec_d0_jn] (el 2 (CONJUNCTS dl))))))))) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "pu" ACCEPT_TAC;
          MATCH_MP_TAC IN_SUBRING_0 THEN USE_THEN "sv" ACCEPT_TAC;
          USE_THEN "op" ACCEPT_TAC];
        DISCH_THEN(LABEL_TAC "oq")] THEN
      SUBGOAL_THEN
       (mk_comb(mk_comb(`(IN):(((1->num)->A)#((1->num)->A)->bool)->
                         ((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`,
                        jnq),mk_comb(x0n_sp,uv)))
      MP_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_SUB_CONST_POS THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; lb; lc; `(red:B->A) (ring_0 k0)`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "fx" ACCEPT_TAC; USE_THEN "pv" ACCEPT_TAC;
          USE_THEN "nB" ACCEPT_TAC;
          USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          MATCH_MP_TAC IN_SUBRING_0 THEN USE_THEN "sv" ACCEPT_TAC;
          USE_THEN "oq" ACCEPT_TAC];
        USE_THEN "su" SUBST1_TAC THEN
        USE_THEN "nj" (fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    MATCH_MP_TAC X0N_INTEGRAL_IN_VALUATION_SUBRING THEN
    MAP_EVERY EXISTS_TAC
     [`k0:B ring`; `hq:real->B`; `N:num`;
      `IMAGE (laurent_const (k0:B ring)) v UNION
       {ring_inv (laurent_field k0) (modular_jnbar k0 hq N)}`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pu" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_place]);
      REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "iu" ACCEPT_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      USE_THEN "pu" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [curve_place]) THEN
      USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "el" ACCEPT_TAC;
      MATCH_MP_TAC X0N_JBAR_QUOTIENT_INTEGRAL THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "hh" ACCEPT_TAC;
        USE_THEN "sv" ACCEPT_TAC; USE_THEN "nz" ACCEPT_TAC]];
    ALL_TAC] THEN
  (* the pointwise law at the quotient *)
  USE_THEN "pw" (MP_TAC o SPECL [wv; e]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pl" ACCEPT_TAC; USE_THEN "ew0" ACCEPT_TAC;
      USE_THEN "reg" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g3")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "g4"))) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier k0 /\ (red:B->A) t IN ring_carrier k`
  (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "rt")) THENL
   [CONJ_TAC THENL
     [USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "tv" ACCEPT_TAC;
      USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "tv" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the value at w is t *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; wv; e; `t:B`]
   CURVE_HAS_VALUE_EVAL_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC; USE_THEN "pl" ACCEPT_TAC;
      USE_THEN "d0" MATCH_MP_TAC THEN USE_THEN "pl" ACCEPT_TAC;
      USE_THEN "el" ACCEPT_TAC; USE_THEN "tk" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h2" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "et") THEN
  (* the value at sp w is red t *)
  MP_TAC(ISPECL
   [`k:A ring`; lb; lc; mk_comb(x0n_sp,wv); mk_comb(rr,e); `(red:B->A) t`]
   CURVE_HAS_VALUE_EVAL_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fx" ACCEPT_TAC; USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "dk" MATCH_MP_TAC THEN USE_THEN "ps" ACCEPT_TAC;
      USE_THEN "rw" MATCH_MP_TAC THEN USE_THEN "ew0" ACCEPT_TAC;
      USE_THEN "rt" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "g4" SUBST1_TAC THEN USE_THEN "et" SUBST1_TAC THEN REFL_TAC);;
(* ------------------------------------------------------------------------- *)
(* Principal divisors go to principal divisors: the push forward by sp of    *)
(* the divisor of f is the divisor of the reduction of c f, for a constant c *)
(* of k0 that brings f into the Gauss ring with nonzero reduction.           *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D5 = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d5 k k0 hq N sp`,
  let fv = `f:((1->num)->B)#((1->num)->B)->bool`
  and dv = `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
  and uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and fz =
   `ring_mul (modular_function_field_bar k0 hq N)
      (laurent_const (k0:B ring) c)
      (f:((1->num)->B)#((1->num)->B)->bool)`
  and rr = `modular_red_loc_hom (k0:B ring,k:A ring) v red N` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_SETTING_TAC THEN
  REWRITE_TAC[place_spec_d5] THEN
  MAP_EVERY X_GEN_TAC [fv; dv] THEN
  INTRO_TAC "fc f0 dg df" THEN
  MP_TAC(ISPECL (x0n_gauss_inst @ [fv])
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC; USE_THEN "rp" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC; USE_THEN "f0" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` MP_TAC) THEN
  INTRO_TAC "cc c0 fw fn" THEN
  EXISTS_TAC (mk_comb(rr,fz)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rw" MATCH_MP_TAC THEN USE_THEN "fw" ACCEPT_TAC;
    USE_THEN "fn" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC uv THEN DISCH_THEN(LABEL_TAC "pu") THEN
  USE_THEN "dv" (MP_TAC o SPECL [fz; dv; uv] o
    GEN_REWRITE_RULE I [PLACE_SPEC_REDUCES_DIVISORS]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "wl" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "fw" ACCEPT_TAC;
    USE_THEN "fw" ACCEPT_TAC;
    USE_THEN "rw" MATCH_MP_TAC THEN USE_THEN "fw" ACCEPT_TAC;
    USE_THEN "fn" ACCEPT_TAC;
    USE_THEN "dg" ACCEPT_TAC;
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    USE_THEN "df" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_ORD_SMUL THEN
    EXISTS_TAC `k0:B ring` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cc" ACCEPT_TAC; USE_THEN "c0" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC];
    USE_THEN "pu" ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* The class map. The push forward of divisors by sp is a homomorphism of    *)
(* the divisor groups that keeps degrees (places have degree 1 on both       *)
(* curves) and carries principal divisors to principal divisors; so the      *)
(* class of the push forward of a representative is a homomorphism of the    *)
(* class groups of degree 0, compatible with the push forward.               *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_PIC0 = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> ?sppic.
              group_homomorphism
               (jzero k0 hq N,
                curve_pic0 (k,x0_function_field k N) (laurent_const k))
               sppic /\
              place_spec_sp_pic0_compat k k0 hq N sp sppic`,
  let dv = `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
  and wv = `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and xv = `x:((1->num)->B)#((1->num)->B)->bool`
  and l0 = `modular_function_field_bar (k0:B ring) hq N`
  and lb = `x0_function_field (k:A ring) N`
  and c0 = `laurent_const (k0:B ring)`
  and cb = `laurent_const (k:A ring)`
  and pl = `{w | curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                             (laurent_const k0) w}`
  and push = `frag_extend
               (frag_of o
                (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                    ((((1->num)->A)#((1->num)->A)->bool)->bool)))` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" (LABEL_TAC "d5" o REWRITE_RULE[place_spec_d5] o
    MATCH_MP X0N_SPEC_D5) THEN
  USE_THEN "hyp" MP_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_LAWS_TAC THEN
  SUBGOAL_THEN `field(x0_function_field (k:A ring) N)` (LABEL_TAC "fB") THENL
   [REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  (* the push forward of a divisor is a divisor of the same degree *)
  SUBGOAL_THEN
   `!d. d IN group_carrier(free_abelian_group
              {w | curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                               (laurent_const k0) w})
        ==> frag_extend (frag_of o sp) d IN
            group_carrier(free_abelian_group
              {u | curve_place (k:A ring,x0_function_field k N)
                               (laurent_const k) u}) /\
            curve_divisor_degree (k,x0_function_field k N) (laurent_const k)
              (frag_extend (frag_of o sp) d) =
            curve_divisor_degree (k0,modular_function_field_bar k0 hq N)
              (laurent_const k0) d`
  (LABEL_TAC "pg") THENL
   [X_GEN_TAC dv THEN DISCH_THEN(LABEL_TAC "dg") THEN
    REWRITE_TAC[o_DEF] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRAG_EXTEND_FRAG_OF_IN THEN EXISTS_TAC pl THEN
      REWRITE_TAC[IN_ELIM_THM; ETA_AX] THEN
      CONJ_TAC THENL [USE_THEN "ty" ACCEPT_TAC; USE_THEN "dg" ACCEPT_TAC];
      MP_TAC(ISPECL [`k0:B ring`; l0; `k:A ring`; lb; c0; cb; x0n_sp; dv]
        CURVE_DIVISOR_DEGREE_LIFT) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "dg" ACCEPT_TAC] THEN
      X_GEN_TAC wv THEN DISCH_TAC THEN
      USE_THEN "d0" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "dk" MATCH_MP_TAC THEN USE_THEN "ty" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; l0; c0; `k:A ring`; lb; cb; push]
    CURVE_PIC0_MAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fl" ACCEPT_TAC;
      USE_THEN "fB" ACCEPT_TAC;
      (* a homomorphism of the divisor groups *)
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC dv THEN DISCH_TAC THEN
        USE_THEN "pg" (fun th -> FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          MATCH_MP th));
        REWRITE_TAC[el 3 (CONJUNCTS FREE_ABELIAN_GROUP); FRAG_EXTEND_ADD]];
      (* degree 0 goes to degree 0 *)
      X_GEN_TAC dv THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg") (LABEL_TAC "dz")) THEN
      USE_THEN "pg" (fun th -> USE_THEN "dg" (fun dg ->
        SUBST1_TAC(CONJUNCT2(MATCH_MP th dg)))) THEN
      USE_THEN "dz" ACCEPT_TAC;
      (* principal divisors go to principal divisors *)
      X_GEN_TAC dv THEN
      DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [IN_CURVE_PRINCIPAL_DIVISORS] o
        CONJUNCT1) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yg")
       (X_CHOOSE_THEN xv (LABEL_TAC "yx"))) THEN
      REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
       [USE_THEN "pg" (fun th -> USE_THEN "yg" (fun yg ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP th yg))));
        USE_THEN "d5" (MP_TAC o SPECL [xv; dv]) THEN
        ANTS_TAC THENL
         [USE_THEN "yg" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "yx" ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh")
   (LABEL_TAC "sa" o BETA_RULE)) THEN
  USE_THEN "sh" (fun th -> EXISTS_TAC (rand(concl th))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[jzero] THEN USE_THEN "sh" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[place_spec_sp_pic0_compat] THEN
  X_GEN_TAC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  DISCH_THEN(LABEL_TAC "hd") THEN
  EXISTS_TAC
   (mk_comb(push,`D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`)) THEN
  USE_THEN "sa" (fun th -> USE_THEN "hd" (fun hd ->
    REWRITE_TAC[MATCH_MP th hd])) THEN
  USE_THEN "pg" (fun th -> USE_THEN "hd" (fun hd ->
    REWRITE_TAC[MATCH_MP th (CONJUNCT1 hd)])) THEN
  USE_THEN "hd" (ACCEPT_TAC o CONJUNCT2));;
(* ------------------------------------------------------------------------- *)
(* Automorphisms of the constants. Let s be an automorphism of k0 that maps  *)
(* v into itself and ph an automorphism of the function field over k such    *)
(* that the action of s on coefficients keeps the Gauss ring and commutes    *)
(* with the reduction through ph. Then every place map that reduces divisors *)
(* commutes with them.                                                       *)
(* ------------------------------------------------------------------------- *)

let X0N_PLACE_MAP_SEMILINEAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp s ph.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        ring_automorphism k0 s /\ (!a. a IN v ==> s a IN v) /\
        ring_automorphism (x0_function_field k N) ph /\
        (!f. f IN modular_localized (k0,k) v red N
             ==> laurent_coeffmap (k0,k0) s f IN
                 modular_localized (k0,k) v red N /\
                 modular_red_loc_hom (k0,k) v red N
                   (laurent_coeffmap (k0,k0) s f) =
                 ph (modular_red_loc_hom (k0,k) v red N f))
        ==> !w. curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) w
                ==> sp (IMAGE (laurent_coeffmap (k0,k0) s) w) =
                    IMAGE ph (sp w)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv as sv ap sr" THEN
  MP_TAC(ISPECL x0n_base_inst X0N_GOOD_REDUCTION_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "set")] THEN
  MP_TAC(ISPECL (x0n_base_inst @ [x0n_sp]) X0N_PLACE_MAP_GENERAL_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gf")] THEN
  MP_TAC(ISPECL x0n_base_inst X0N_BASE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hh" o CONJUNCT1)] THEN
  USE_THEN "as" (LABEL_TAC "sh" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    REWRITE_RULE[ring_automorphism]) THEN
  MP_TAC(ISPECL
   (x0n_gauss_inst @
    [`modular_jbar (k0:B ring) hq`; x0n_sp;
     `laurent_coeffmap (k0:B ring,k0) s`; `s:B->B`;
     `ph:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`])
   GOOD_REDUCTION_PLACE_MAP_SEMILINEAR) THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gf" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `s:B->B`]
        LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
      REWRITE_TAC[GSYM modular_function_field_bar] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "hh" ACCEPT_TAC;
        USE_THEN "as" ACCEPT_TAC];
      USE_THEN "as" ACCEPT_TAC;
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "fk0" ACCEPT_TAC;
        USE_THEN "sh" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "sv" ACCEPT_TAC;
      USE_THEN "ap" ACCEPT_TAC;
      USE_THEN "sr" ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* Two elements of v whose difference lies in the maximal ideal have the     *)
(* same reduction.                                                           *)
let X0N_RED_EQ_OF_SUB_IN_IDEAL = prove
 (`!(k:A ring) (k0:B ring) v m (red:B->A) x y.
        valuation_subring k0 v /\
        maximal_ideal (subring_generated k0 v) m /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        x IN v /\ y IN v /\ ring_sub k0 x y IN m
        ==> red x = red y`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs mi hr ker xv yv dm" THEN
  USE_THEN "vs" (LABEL_TAC "sv" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  USE_THEN "sv" (LABEL_TAC "cv" o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING)
  THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ANTS_TAC THENL [USE_THEN "vs" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "mi" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> USE_THEN "dm" (MP_TAC o
    REWRITE_RULE[IN_ELIM_THM] o SUBS[th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
  USE_THEN "ker" (MP_TAC o SPEC `ring_sub k0 (x:B) y`) THEN
  ANTS_TAC THENL [USE_THEN "d1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "d2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hr" (MP_TAC o SPECL [`x:B`; `y:B`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  USE_THEN "cv" (fun th -> REWRITE_TAC[th; RING_SUB_SUBRING_GENERATED]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "xv" ACCEPT_TAC; USE_THEN "yv" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(red:B->A) x IN ring_carrier k /\ red y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k0 (v:B->bool)` THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cv" SUBST1_TAC THENL
     [USE_THEN "xv" ACCEPT_TAC; USE_THEN "yv" ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The inertia law: an element of the inertia group of v acts on the places  *)
(* of the function field over k0 without changing their images under sp.     *)
(* (It maps v into itself and is the identity after reduction.)              *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D6_INERTIA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d6_inertia k0 hq N v m sp`,
  let wv = `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and fv = `f:((1->num)->B)#((1->num)->B)->bool`
  and rr = `modular_red_loc_hom (k0:B ring,k:A ring) v red N` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" MP_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_SETTING_TAC THEN
  USE_THEN "vl" (LABEL_TAC "mi" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  REWRITE_TAC[place_spec_d6_inertia] THEN
  MAP_EVERY X_GEN_TAC [`s:B->B`; wv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "si") (LABEL_TAC "pl")) THEN
  (* what an element of the inertia group is *)
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `s:B->B`]
    VALUATION_SUBRING_INERTIA_GROUP_CLAUSES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "alg" (ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      USE_THEN "vs" ACCEPT_TAC; USE_THEN "mi" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "si" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg")
   (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2"))) THEN
  USE_THEN "sg" (LABEL_TAC "sa" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  USE_THEN "sa" (LABEL_TAC "sh" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    REWRITE_RULE[ring_automorphism]) THEN
  SUBGOAL_THEN `!a. a IN v ==> (s:B->B) a IN v` (LABEL_TAC "s3") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    USE_THEN "s1" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL
     [USE_THEN "vk" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (x0n_base_inst @
    [x0n_sp; `s:B->B`;
     `I:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`])
   X0N_PLACE_MAP_SEMILINEAR) THEN
  ANTS_TAC THENL
   [USE_THEN "hyp" (fun th ->
      REWRITE_TAC[th; RING_AUTOMORPHISM_I; I_THM]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sa" ACCEPT_TAC; USE_THEN "s3" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC fv THEN DISCH_THEN(LABEL_TAC "fw") THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`; `s:B->B`;
      `\a:A. a`; fv] MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "fk" ACCEPT_TAC;
        USE_THEN "sv" ACCEPT_TAC; USE_THEN "hr" ACCEPT_TAC;
        USE_THEN "nz" ACCEPT_TAC; USE_THEN "sh" ACCEPT_TAC;
        USE_THEN "s3" ACCEPT_TAC;
        REWRITE_TAC[RING_HOMOMORPHISM_ID];
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC X0N_RED_EQ_OF_SUB_IN_IDEAL THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `k0:B ring`; `v:B->bool`; `m:B->bool`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "vs" ACCEPT_TAC; USE_THEN "mi" ACCEPT_TAC;
          USE_THEN "hr" ACCEPT_TAC; USE_THEN "ker" ACCEPT_TAC;
          USE_THEN "s3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "s2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "fw" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_ID THEN
    CONJ_TAC THENL [USE_THEN "fk" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rw" (fun th -> USE_THEN "fw" (MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    DISCH_THEN(MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [USE_THEN "pl" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_I]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius law: a Frobenius element at v acts on the places of the     *)
(* function field over k0 as the Frobenius map of the places of the curve    *)
(* over k acts on their images. (It maps v into itself and is the q-th power *)
(* after reduction.)                                                         *)
(* ------------------------------------------------------------------------- *)

let X0N_SPEC_D6_FROBENIUS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> place_spec_d6_frobenius k k0 hq N q v m sp`,
  let wv = `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" MP_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty dv" THEN
  X0N_SETTING_TAC THEN
  USE_THEN "vl" (LABEL_TAC "mi" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  USE_THEN "ack" (LABEL_TAC "pk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT) THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)`
  (LABEL_TAC "fh") THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  USE_THEN "sv" (LABEL_TAC "cv" o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING)
  THEN
  REWRITE_TAC[place_spec_d6_frobenius; is_frobenius_at] THEN
  MAP_EVERY X_GEN_TAC [`s:B->B`; wv] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "sd") (LABEL_TAC "s2")) (LABEL_TAC "pl")) THEN
  USE_THEN "ty" (fun th -> USE_THEN "pl" (LABEL_TAC "ps" o MATCH_MP th)) THEN
  (* a Frobenius element is an automorphism that maps v onto itself *)
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`] VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "vs" ACCEPT_TAC; USE_THEN "mi" ACCEPT_TAC];
    DISCH_THEN(fun th -> USE_THEN "sd" (MP_TAC o
      REWRITE_RULE[IN_ELIM_THM] o SUBS[th]))] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "iv")) THEN
  USE_THEN "sg" (LABEL_TAC "sa" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  USE_THEN "sa" (LABEL_TAC "sh" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    REWRITE_RULE[ring_automorphism]) THEN
  SUBGOAL_THEN `!a. a IN v ==> (s:B->B) a IN v` (LABEL_TAC "s3") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    USE_THEN "iv" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    ARITH_FROB_C_RING_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pk" ACCEPT_TAC; USE_THEN "pq" ACCEPT_TAC;
      USE_THEN "ch" ACCEPT_TAC; USE_THEN "nz" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "fa")] THEN
  MP_TAC(ISPECL
   (x0n_base_inst @
    [x0n_sp; `s:B->B`; `FST(arith_frob_c (k:A ring) q N)`])
   X0N_PLACE_MAP_SEMILINEAR) THEN
  ANTS_TAC THENL
   [USE_THEN "hyp" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sa" ACCEPT_TAC; USE_THEN "s3" ACCEPT_TAC;
      USE_THEN "fa" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC fv THEN DISCH_THEN(LABEL_TAC "fw") THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`; `s:B->B`;
      `\c:A. ring_pow k c q`; fv] MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fk0" ACCEPT_TAC; USE_THEN "fk" ACCEPT_TAC;
        USE_THEN "sv" ACCEPT_TAC; USE_THEN "hr" ACCEPT_TAC;
        USE_THEN "nz" ACCEPT_TAC; USE_THEN "sh" ACCEPT_TAC;
        USE_THEN "s3" ACCEPT_TAC; USE_THEN "fh" ACCEPT_TAC;
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `k0:B ring`; `v:B->bool`; `m:B->bool`; `red:B->A`;
          `(s:B->B) a`; `ring_pow k0 (a:B) q`]
         X0N_RED_EQ_OF_SUB_IN_IDEAL) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [USE_THEN "vs" ACCEPT_TAC; USE_THEN "mi" ACCEPT_TAC;
            USE_THEN "hr" ACCEPT_TAC; USE_THEN "ker" ACCEPT_TAC;
            USE_THEN "s3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THENL
             [USE_THEN "sv" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
            USE_THEN "s2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "hr" (MP_TAC o SPECL [`a:B`; `q:num`] o
          MATCH_MP RING_HOMOMORPHISM_POW) THEN
        USE_THEN "cv" (fun th ->
          REWRITE_TAC[th; RING_POW_SUBRING_GENERATED]) THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fw" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rw" (fun th -> USE_THEN "fw" (fun fw ->
      REWRITE_TAC[arith_frob_c; MATCH_MP th fw]));
    DISCH_THEN(MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [USE_THEN "pl" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pk" ACCEPT_TAC; USE_THEN "pq" ACCEPT_TAC;
      USE_THEN "ch" ACCEPT_TAC; USE_THEN "nz" ACCEPT_TAC;
      USE_THEN "ps" ACCEPT_TAC]]);;
(* ------------------------------------------------------------------------- *)
(* Every place map that reduces divisors is a place specialization: the      *)
(* thirteen laws and the class map.                                          *)
(* ------------------------------------------------------------------------- *)

let X0N_PLACE_SPECIALIZATION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> ?sppic. place_specialization k k0 hq N q v m red sp sppic`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ha hb ty dv" THEN
  SUBGOAL_THEN
   `field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) (hq:real->B) /\ prime q /\
    ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
    field (k:A ring) /\
    ring_homomorphism(subring_generated k0 v,k) (red:B->A) /\
    IMAGE red v = ring_carrier k /\
    (!a. a IN v ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
    (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) w
         ==> curve_place (k,x0_function_field k N) (laurent_const k)
                         (sp w)) /\
    place_spec_reduces_divisors k k0 hq N v red sp`
  (LABEL_TAC "hyp") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL x0n_base_inst X0N_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hyp" (X_CHOOSE_THEN
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "sh") (LABEL_TAC "sc")) o
    MATCH_MP X0N_SPEC_PIC0) THEN
  EXISTS_TAC
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)` THEN
  REWRITE_TAC[place_specialization] THEN
  USE_THEN "hyp" (fun th -> REWRITE_TAC
   [MATCH_MP X0N_SPEC_D0_LAWS th; MATCH_MP X0N_SPEC_D5 th;
    MATCH_MP X0N_SPEC_D6_INERTIA th; MATCH_MP X0N_SPEC_D6_FROBENIUS th;
    MATCH_MP X0N_SPEC_D7_INFTY th; MATCH_MP X0N_SPEC_D7_ZERO th]) THEN
  USE_THEN "sh" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ty" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [(* the two laws on the Hecke correspondence: the re-based theorems of   *)
    (* FLT/mg_x0model_d1.ml and FLT/mg_x0model_d2.ml                        *)
    MATCH_MP_TAC X0NQ_SPPLACE_D1_OF_LEVEL THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `red:B->A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X0NQ_SPPLACE_D2_OF_LEVEL THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `red:B->A`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[place_spec_d4] THEN
    USE_THEN "hyp" (ACCEPT_TAC o MATCH_MP X0N_PLACE_MAP_SURJECTIVE)]);;

the_interface := mg_x0n_laws_saved_interface;;
type_invention_error := mg_x0n_laws_saved_tie;;
