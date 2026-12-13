(* ========================================================================= *)
(* The norm of the second Hecke embedding of X_H(M) under q-expansion.       *)
(*                                                                           *)
(* k an algebraically closed field of characteristic 0, l a prime not        *)
(* dividing M, XB the function field of X_H(M) over k and XT that of the     *)
(* curve of Gamma_H(M) INTER Gamma_0(M l), both inside k((q)); alpha the     *)
(* inclusion of XB in XT and beta: x(q) |-> x(q^l). XT has degree l + 1      *)
(* over alpha(XB), and it has l + 1 homomorphisms into k((q)) that restrict  *)
(* on alpha(XB) to x(q) |-> x(q^l): the map y(q) |-> y(q^l), and for each    *)
(* l-th root of unity c the map y |-> (w y)(c q), w the automorphism of XT   *)
(* with w alpha = beta and w beta = alpha <l>. They are pairwise distinct    *)
(* (seen on j and on the preimage of j(q^l) under the diamond automorphism,  *)
(* by the coefficient of 1/q), so the image of the norm of y under           *)
(* x(q) |-> x(q^l) is the product of the l + 1 images of y. For y = beta u:  *)
(*   N(beta u)(q^l) = prod_{b < l} (<l> u)(zeta^b q) * u(q^(l^2)).           *)
(* ========================================================================= *)

let mg_red_norm_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_galois.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ops_degree.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj2.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/mf_frickesum.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_dazlevel.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ops_posdet.ml";;
type_invention_error := false;;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "FLT/modcurve_starbank.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_zetaeven.ml";;
type_invention_error := false;;
needs "FLT/cyclotomicembed.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclofixed.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffadjoin.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffdvd.ml";;
type_invention_error := false;;
needs "FLT/modcurve_alintegral.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ops_exchange.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/algebranormhoms.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_lambdasplit.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := true;;

let mg_red_norm_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Restriction of homomorphisms to a base change of a field of Laurent       *)
(* series, preimages under field automorphisms, and the coefficient of       *)
(* 1/q of x(q^n).                                                            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_HOMOMORPHISM_RESTRICT = prove
 (`!(k:A ring) (k':B ring) (h:A->B) f0 (r:C ring)
     (f:(((1->num)->B)#((1->num)->B)->bool)->C).
        ring_homomorphism (laurent_field k',r) f
        ==> ring_homomorphism (laurent_base_change (k,k') h f0,r) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_base_change] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_ACCEPT_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED);;

let LAURENT_BASE_CHANGE_SUBSET_LAURENT = prove
 (`!(k:A ring) (k':B ring) (h:A->B) f0 x.
        x IN ring_carrier (laurent_base_change (k,k') h f0)
        ==> x IN ring_carrier (laurent_field k')`,
  REWRITE_TAC[laurent_base_change] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

let GALOIS_GROUP_EXISTS_PREIMAGE = prove
 (`!(h:A->B) f k l y.
        f IN group_carrier(galois_group(k,l) h) /\ y IN ring_carrier l
        ==> ?x. x IN ring_carrier l /\ f x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IMAGE) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LAURENT_COEFF_NEG1_QEXPAND = prove
 (`!(k:A ring) n z.
        field k /\ 2 <= n /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k (--(&1):int) (laurent_qexpand k n z) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_QEXPAND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_ONE] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 1)`]);;

(* ------------------------------------------------------------------------- *)
(* The field of X_H(M) over an algebraic closure of the rationals: the       *)
(* constants and the function j.                                             *)
(* ------------------------------------------------------------------------- *)

let XH_FUNCTION_FIELD_BAR_FACTS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
        ==> field k /\ ring_homomorphism (rational_field,k) h /\
            ring_char k = 0 /\
            laurent_base_change (rational_field,k) (h:real->B)
                (xh_function_field M H) = qexp_function_field_c k (gammaH M {n
                | &n IN H}) /\
            modular_jq k IN ring_carrier (laurent_base_change
                (rational_field,k) (h:real->B) (xh_function_field M H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `gammaH M {n | &n IN (H:int->bool)}`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_FINITE_INDEX_T];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of beta u under q-expansion.                                     *)
(* ------------------------------------------------------------------------- *)

let QEXPAND_NORM_HECKE_BETA_H_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l zeta u.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ hecke_diamond_inputs_h_all k h M H /\
        zeta IN ring_carrier k /\ ring_order k zeta = l /\
        u IN ring_carrier (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
        ==> laurent_qexpand k l
             (algebra_norm (laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H),laurent_base_change (rational_field,k)
                 (h:real->B) (xh_top_function_field_c rational_field M H (M *
                 l)))
                 (hecke_alpha_h_bar k M H l)
                (hecke_beta_h_bar k M H l u)) =
            ring_mul (laurent_field k)
             (ring_product (laurent_field k) (0..l-1)
                (\b. laurent_qtwist k (ring_pow k zeta b)
                       (diamond_aut_h_bar k h M H l u)))
             (laurent_qexpand k l (laurent_qexpand k l u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 4 cs]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [hecke_inputs_h_along] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs; el 5 cs]) THEN
  SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `hecke_diamond_inputs_h_all (k:B ring) h M H` THEN
    REWRITE_TAC[hecke_diamond_inputs_h_all] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `w:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
      bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    FINRANK_ALONG_HECKE_ALPHA_H_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hecke_alpha_h_bar (k:B ring) M H l = (\x. x) /\
    hecke_beta_h_bar (k:B ring) M H l = laurent_qexpand k l`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; hecke_beta_h_bar;
                    hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of];
    ALL_TAC] THEN
  ABBREV_TAC `XB:((((1->num)->B)#((1->num)->B)->bool)ring) =
      laurent_base_change (rational_field,k) (h:real->B) (xh_function_field M
      H)` THEN
  ABBREV_TAC `XT:((((1->num)->B)#((1->num)->B)->bool)ring) =
      laurent_base_change (rational_field,k) (h:real->B)
      (xh_top_function_field_c rational_field M H (M * l))` THEN
  SUBGOAL_THEN `field (laurent_field (k:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
       (XB:((((1->num)->B)#((1->num)->B)->bool)ring),XT:((((1->num)->B)#((1->
       num)->B)->bool)ring)) (\x. x) /\
    finite_extension
        (XB:((((1->num)->B)#((1->num)->B)->bool)ring),XT:((((1->num)->B)#((1->
        num)->B)->bool)ring)) (\x. x) /\
    ring_homomorphism
        (XB:((((1->num)->B)#((1->num)->B)->bool)ring),XT:((((1->num)->B)#((1->
        num)->B)->bool)ring)) (laurent_qexpand (k:B ring) l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\x:((1->num)->B)#((1->num)->B)->bool. x`;
          `XB:((((1->num)->B)#((1->num)->B)->bool)ring)`;
          `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`]
        EXTENSION_DEGREE_EQ_0) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ]];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (XB:((((1->num)->B)#((1->num)->B)->bool)ring)) ==> x
       IN ring_carrier (XT:((((1->num)->B)#((1->num)->B)->bool)ring))) /\
    (!x. x IN ring_carrier (XT:((((1->num)->B)#((1->num)->B)->bool)ring)) ==> x
        IN ring_carrier (laurent_field (k:B ring))) /\
    (!x. x IN ring_carrier (XB:((((1->num)->B)#((1->num)->B)->bool)ring)) ==> x
        IN ring_carrier (laurent_field (k:B ring))) /\
    (!x. x IN ring_carrier (XB:((((1->num)->B)#((1->num)->B)->bool)ring)) ==>
        laurent_qexpand (k:B ring) l x IN ring_carrier
        (XT:((((1->num)->B)#((1->num)->B)->bool)ring))) /\
    (!x. x IN ring_carrier (laurent_field (k:B ring)) ==> laurent_qexpand (k:B
        ring) l x IN ring_carrier (laurent_field (k:B ring)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`XB:((((1->num)->B)#((1->num)->B)->bool)ring)`;
          `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`;
          `\x:((1->num)->B)#((1->num)->B)->bool. x`;
          `x:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "XT" THEN GEN_TAC THEN
      MATCH_ACCEPT_TAC LAURENT_BASE_CHANGE_SUBSET_LAURENT;
      EXPAND_TAC "XB" THEN GEN_TAC THEN
      MATCH_ACCEPT_TAC LAURENT_BASE_CHANGE_SUBSET_LAURENT;
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `XB:((((1->num)->B)#((1->num)->B)->bool)ring)` THEN
          ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_QEXPAND]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. ring_homomorphism (laurent_field (k:B ring),laurent_field (k:B ring)) f
        ==> ring_homomorphism
            (XT:((((1->num)->B)#((1->num)->B)->bool)ring),laurent_field (k:B
            ring)) f /\
            ring_homomorphism
                (XB:((((1->num)->B)#((1->num)->B)->bool)ring),laurent_field
                (k:B ring)) f`
  (LABEL_TAC "res") THENL
   [MAP_EVERY EXPAND_TAC ["XB"; "XT"] THEN GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC LAURENT_BASE_CHANGE_HOMOMORPHISM_RESTRICT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(zeta = ring_0 (k:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order (k:B ring) (ring_0 k) = l` THEN
    REWRITE_TAC[RING_ORDER_0] THEN COND_CASES_TAC THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `prime l` THEN REWRITE_TAC[SYM th; PRIME_0; PRIME_1]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (k:B ring) zeta l = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `zeta:B`; `l:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num`) THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_pow k zeta i IN ring_carrier (k:B ring) /\
        ~(ring_pow k zeta i = ring_0 k) /\
        ring_pow k (ring_pow k zeta i) l = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
       (XT:((((1->num)->B)#((1->num)->B)->bool)ring),laurent_field (k:B ring))
       (laurent_qexpand (k:B ring) l) /\
    ring_homomorphism
        (XB:((((1->num)->B)#((1->num)->B)->bool)ring),laurent_field (k:B ring))
        (laurent_qexpand (k:B ring) l)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "res" MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_homomorphism
       (XT:((((1->num)->B)#((1->num)->B)->bool)ring),laurent_field (k:B ring))
       (\x. laurent_qtwist (k:B ring) (ring_pow k zeta i) (w x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`XT:((((1->num)->B)#((1->num)->B)->bool)ring)`;
        `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`; `laurent_field (k:B
        ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool)`; `laurent_qtwist (k:B ring) (ring_pow k zeta i)`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`laurent_const (k:B ring)`;
         `w:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
         bool)`;
                     `k:B ring`;
                         `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`]
                         GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:B ring`; `ring_pow (k:B ring) zeta i`]
        RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        USE_THEN "res" (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP th))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < l /\ j < l /\ ~(i = j)
          ==> ?x. x IN ring_carrier
              (XT:((((1->num)->B)#((1->num)->B)->bool)ring)) /\
                  ~(laurent_qtwist (k:B ring) (ring_pow k zeta i) (w x) =
                      laurent_qtwist (k:B ring) (ring_pow k zeta j) (w x))`
  (LABEL_TAC "A") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_const (k:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool)`;
                   `k:B ring`; `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`;
                       `modular_jq (k:B ring)`]
      GALOIS_GROUP_EXISTS_PREIMAGE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:B ring) (--(&1):int)`) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:B ring)`) THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
    ASM_SIMP_TAC[RING_POW_EQ_LT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < l
        ==> ~(!x. x IN ring_carrier
            (XT:((((1->num)->B)#((1->num)->B)->bool)ring)) ==> laurent_qtwist
            (k:B ring) (ring_pow k zeta i) (w x) = laurent_qexpand (k:B ring) l
            x)`
  (LABEL_TAC "B") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "eq") THEN
    MP_TAC(ISPECL [`laurent_const (k:B ring)`; `diamond_aut_h_bar (k:B ring) h
        M H l`;
                   `k:B ring`; `XB:((((1->num)->B)#((1->num)->B)->bool)ring)`;
                       `modular_jq (k:B ring)`]
      GALOIS_GROUP_EXISTS_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:((1->num)->B)#((1->num)->B)->bool`
        STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `laurent_qexpand (k:B ring) l x0`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:B ring) (--(&1):int)`) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ;
                 LAURENT_COEFF_NEG1_QEXPAND; PRIME_GE_2; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:((1->num)->B)#((1->num)->B)->bool. x`;
      `XB:((((1->num)->B)#((1->num)->B)->bool)ring)`;
      `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `bs:num->((1->num)->B)#((1->num)->B)->bool`) THEN
  SUBGOAL_THEN `~(l <= l - 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(l = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qexpand (k:B ring) l (laurent_qexpand (k:B ring) l u)
      IN ring_carrier (laurent_field (k:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`XB:((((1->num)->B)#((1->num)->B)->bool)ring)`;
       `XT:((((1->num)->B)#((1->num)->B)->bool)ring)`; `laurent_field (k:B
       ring)`; `\x:((1->num)->B)#((1->num)->B)->bool. x`; `laurent_qexpand (k:B
       ring) l`; `l + 1`;
    `bs:num->((1->num)->B)#((1->num)->B)->bool`; `0..l`;
    `\i (x:((1->num)->B)#((1->num)->B)->bool). if i = l then laurent_qexpand
        (k:B ring) l x else laurent_qtwist (k:B ring) (ring_pow k zeta i) (w
        x)`;
    `laurent_qexpand (k:B ring) l u`]
   ALGEBRA_NORM_EQ_PRODUCT_ALGEBRA_HOMS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0; IN_NUMSEG; LE_0] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i:num = l` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      ASM_CASES_TAC `i:num = l` THEN ASM_CASES_TAC `j:num = l` THEN
      ASM_REWRITE_TAC[LE_REFL] THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (ASSUME_TAC o ONCE_REWRITE_RULE[EQ_SYM_EQ])) THEN
        USE_THEN "B" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LT_LE]; ASM_REWRITE_TAC[]];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
        USE_THEN "B" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LT_LE]; ASM_REWRITE_TAC[]];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
        ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "A" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LT_LE]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
            STRIP_ASSUME_TAC) THEN
        REMOVE_THEN "eq" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`)
            THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `0..l = l INSERT (0..l-1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_NUMSEG] THEN
    UNDISCH_TAC `~(l = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG] THEN
  ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC(MESON[RING_MUL_SYM]
   `!r (a:A) p1 p2.
        p1 = p2 /\ a IN ring_carrier r /\ p2 IN ring_carrier r
        ==> ring_mul r a p1 = ring_mul r p2 a`) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(i:num = l)` (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC [`i <= l - 1`; `~(l = 0)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

the_interface := mg_red_norm_saved_interface;;
type_invention_error := mg_red_norm_saved_tie;;
