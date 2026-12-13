(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the sum law of a       *)
(* prolongation tuple.                                                       *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* over q with residue map red onto a field k of characteristic q. A         *)
(* prolongation tuple (redbar,iota,(w1,r1),(w2,r2))                          *)
(* (FLT/modcurve_prolongtuple.ml) consists of two regular prolongations of   *)
(* v to the function field of level N q over k0, exchanged by the            *)
(* Atkin-Lehner involution, with residue field the function field of level   *)
(* N.                                                                        *)
(*                                                                           *)
(* The file holds one theorem and what it rests on:                          *)
(*  - X0NQ_REDUCE_FST_DIVISOR (the sum law): for a function f that is a unit *)
(*    of both prolongations, the image of the divisor of f under the first   *)
(*    reduction has at Frobenius u the order of the first residue of f there *)
(*    plus the order of the second residue at u. It comes from the reduction *)
(*    of the norm along the first map of level N.                            *)
(* and five lemmas on the same objects that the cusp law uses: the kernel of *)
(* the residue map (X0NQ_RESIDUE_MAP_KERNEL, X0NQ_RED_IMAGE), the            *)
(* restrictions and reductions of a place of level N q                       *)
(* (X0NQ_REDUCE_PLACES), the Atkin-Lehner involution on the functions of     *)
(* level N (X0NQ_ATKIN_LEHNER_BAR_ALPHA) and the two maps of level N         *)
(* (X0NQ_HECKE_BAR_IN).                                                      *)
(*                                                                           *)
(* The proof uses the reduction of the norm along the first map of level N   *)
(* (X0NQ_NORM_REDUCTION) and the existence of an Atkin-Lehner automorphism   *)
(* of the full function field.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

let mg_x0model_sumlaw_saved_tie = !type_invention_error;;
(* Some of the needs lines below stand only for the order of the load: with  *)
(* the calls of prioritize_ in front of them they make every file be read    *)
(* under an order of the numeral priorities under which it has been read     *)
(* before.                                                                   *)
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placewidth.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/modcurve_heckefibregeom.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveresiduedisc.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/nodecoeffdvr.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curveannulus.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveattached.ml";;
type_invention_error := false;;
needs "FLT/modcurve_nodeordgen.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_normred.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_localized.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_chartbase.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
let mg_x0model_sumlaw_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fibremodelpifin_state.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
type_invention_error := mg_x0model_sumlaw_saved_tie_1;;
needs "FLT/modcurve_cosetslice.ml";;
needs "FLT/modcurve_gaussvaluation.ml";;
needs "FLT/modcurve_affinebaseinfcoeffs_state.ml";;
needs "FLT/fibremodelpiinf_state.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "Library/agm.ml";;
needs "FLT/modcurve_spplaceord_state.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := true;;

let mg_x0model_sumlaw_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The kernel of a ring homomorphism of a valuation subring onto a field is  *)
(* the set of its non-units.                                                 *)
let X0NQ_RESIDUE_MAP_KERNEL = prove
 (`!(k0:B ring) v (k:A ring) (red:B->A).
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k
        ==> !a. a IN v
                ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `k:A ring`; `red:B->A`]
    MAXIMAL_IDEAL_EPIMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[]);;

(* The reduction map sends v into k and, when onto, hits every element.      *)
let X0NQ_RED_IMAGE = prove
 (`!v (k:A ring) (red:B->A).
        IMAGE red v = ring_carrier k
        ==> (!x. x IN v ==> red x IN ring_carrier k) /\
            (!y. y IN ring_carrier k ==> ?a. a IN v /\ red a = y)`,
  REPEAT GEN_TAC THEN SET_TAC[]);;

(* The operations of the function field of level n over k0 are those of the  *)
(* Laurent field.                                                            *)
let X0NQ_BAR_FIELD_OPS = prove
 (`!(k0:B ring) (hq:real->B) n.
        ring_0(modular_function_field_bar k0 hq n) =
        ring_0(laurent_field k0) /\
        ring_1(modular_function_field_bar k0 hq n) =
        ring_1(laurent_field k0) /\
        ring_mul(modular_function_field_bar k0 hq n) =
        ring_mul(laurent_field k0) /\
        ring_carrier(modular_function_field_bar k0 hq n) SUBSET
        ring_carrier(laurent_field k0) /\
        (field k0 ==> field(modular_function_field_bar k0 hq n))`,
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]);;

(* The modular ring of level M lies in the function field of level M over    *)
(* k0.                                                                       *)
let X0NQ_MODULAR_RING_SUBSET_BAR = prove
 (`!(k0:B ring) (hq:real->B) v M.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v SUBSET ring_carrier k0 /\ ~(M = 0)
        ==> modular_ring k0 v M SUBSET
            ring_carrier(modular_function_field_bar k0 hq M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_RING] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBRING_SUBFIELD_GENERATED]] THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
    DISCH_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `M:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFMAP;
                 modular_function_field_bar];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `M:num`]
      MODULAR_JNBAR_IN_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MODULAR_JNBAR; MODULAR_JQ_COEFFMAP_QEXPAND;
                 modular_function_field_bar]]);;

(* An element of the modular ring: it lies in the function field of level N  *)
(* over k0, it has integral coefficients, its reduction lies in the function *)
(* field over k, and it is non-zero when its reduction is.                   *)
let X0NQ_MODULAR_RING_ELEMENT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A) r.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ field k /\
        v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ r IN modular_ring k0 v N
        ==> r IN ring_carrier(modular_function_field_bar k0 hq N) /\
            r IN laurent_integral_coeffs k0 v /\
            laurent_coeffmap (k0,k) red r IN ring_carrier(x0_function_field k
                N) /\
            (~(laurent_coeffmap (k0,k) red r = ring_0(laurent_field k))
             ==> ~(r = ring_0(modular_function_field_bar k0 hq N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `N:num`]
    X0NQ_MODULAR_RING_SUBSET_BAR) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `N:num`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_RING_COEFFMAP_X0 THEN EXISTS_TAC `v:B->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[X0NQ_BAR_FIELD_OPS] THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]);;

(* The pushforward of a divisor on places of degree one is the image under   *)
(* the restriction of places.                                                *)
let CURVE_DIVISOR_PUSHFORWARD_RATIONAL_PLACES = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
        (!w. curve_place (k,l') (j o h) w
             ==> curve_place_degree (k,l') (j o h) w = 1)
        ==> curve_divisor_pushforward (l,l') j d =
            frag_extend
             (frag_of o (\w. {x | x IN ring_carrier l /\ j x IN w})) d`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [curve_divisor_pushforward] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group
              {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `w:C->bool`]
   CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF; o_THM]);;

(* The function field of level N q over that of level N: a finite separable  *)
(* extension along the first map, which fixes the constants.                 *)
let X0NQ_HECKE_ALPHA_BAR_SEPARABLE = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0)
        ==> field_extension (k0,modular_function_field_bar k0 hq N)
            (laurent_const k0) /\
            finite_extension (modular_function_field_bar k0 hq
                N,modular_function_field_bar k0 hq (N * q)) (hecke_alpha_bar k0
                N q) /\
            algebraic_extension (modular_function_field_bar k0 hq
                N,modular_function_field_bar k0 hq (N * q)) (hecke_alpha_bar k0
                N q) /\
            separable_extension (modular_function_field_bar k0 hq
                N,modular_function_field_bar k0 hq (N * q)) (hecke_alpha_bar k0
                N q) /\
            hecke_alpha_bar k0 N q o laurent_const k0 = laurent_const k0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_char (k0:B ring) = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      ASM_SMT_TAC[field_extension; RING_CHAR_MONOMORPHIC_IMAGE]];
    REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]]);;

(* The steps of the proof below after the reduction of the norm: the         *)
(* pushforward of the divisor of f is the divisor of the norm of f, and it   *)
(* is the image of the divisor under the restriction of places.              *)
let M4_REDUCE_FST_TAC =
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_HECKE_ALPHA_BAR_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
       `modular_function_field_bar (k0:B ring) hq (N * q)`; `laurent_const
       (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`; `f:((1->num)->B)#((1->num)->B)->bool`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
       `modular_function_field_bar (k0:B ring) hq (N * q)`; `laurent_const
       (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`algebra_norm (modular_function_field_bar (k0:B
      ring) hq N, modular_function_field_bar k0 hq (N * q)) (hecke_alpha_bar k0
      N q) (f:((1->num)->B)#((1->num)->B)->bool)`; `curve_divisor_pushforward
      (modular_function_field_bar (k0:B ring) hq N, modular_function_field_bar
      k0 hq (N * q)) (hecke_alpha_bar k0 N q)
      (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`;
      `frob_on_places_geom_level (k:A ring) q N
      (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`] o
    GEN_REWRITE_RULE I [PLACE_SPEC_REDUCES_DIVISORS]) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_RED_LOC_HOM_MEM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
       `modular_function_field_bar (k0:B ring) hq (N * q)`; `laurent_const
       (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_RATIONAL_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
  SUBGOAL_THEN
   `(frag_of o (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))) o
    (\w. {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
        hecke_alpha_bar k0 N q x IN w}) =
    frag_of o place_spec_reduce_fst k0 hq N q sp`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; place_spec_reduce_fst]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* The image of the divisor of a common unit f under the first reduction    *)
(* has at Frobenius u the order of the first residue of f there plus the     *)
(* order of the second residue at u.                                         *)
let X0NQ_REDUCE_FST_DIVISOR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 f D u.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        f IN w1 /\ f IN w2 /\
        ~(r1 f = ring_0(x0_function_field_full kr N)) /\ ~(r2 f =
            ring_0(x0_function_field_full kr N)) /\
        D IN group_carrier(free_abelian_group {W | curve_place
            (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
            W}) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (W)
             ==> dest_frag D W = curve_ord (modular_function_field_bar k0 hq (N
                 * q)) W f) /\
        curve_place (k,x0_function_field k N) (laurent_const k) (u)
        ==> dest_frag
             (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp) D)
             (frob_on_places_geom_level k q N (u)) =
            curve_ord (x0_function_field k N) (frob_on_places_geom_level k q N
                (u)) (iota(r1 f)) +
            curve_ord (x0_function_field k N) u (iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL X0NQ_NORM_REDUCTION) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN M4_REDUCE_FST_TAC);;

(* The restriction of a place of level N q is a place of level N, and its    *)
(* two reductions are places.                                                *)
let X0NQ_REDUCE_PLACES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (W)
        ==> curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const
            k0)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_alpha_bar k0 N q x IN W} /\
            curve_place (k,x0_function_field k N) (laurent_const k)
                (place_spec_reduce_fst k0 hq N q sp (W)) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
                (place_spec_reduce_snd k0 hq N q sp (W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_HECKE_ALPHA_BAR_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
    `laurent_const (k0:B ring)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM; hecke_beta_bar] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
       `modular_function_field_bar (k0:B ring) hq (N * q)`; `laurent_const
       (k0:B ring)`;
    `hecke_alpha_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_RESTRICT)
        THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
       `modular_function_field_bar (k0:B ring) hq (N * q)`; `laurent_const
       (k0:B ring)`;
    `hecke_beta_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_RESTRICT)
        THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[place_spec_reduce_fst; place_spec_reduce_snd]);;

(* On the functions of level N the Atkin-Lehner involution of level N q is   *)
(* the substitution of q-th powers (it swaps the two maps of level N).       *)
let X0NQ_ATKIN_LEHNER_BAR_ALPHA = prove
 (`!(k0:B ring) (hq:real->B) N q x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\
        x IN ring_carrier(modular_function_field_bar k0 hq N)
        ==> atkin_lehner_bar k0 hq N q x = laurent_qexpand k0 q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `atkin_lehner_involution_full N q`] GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool` o CONJUNCT1)
      THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; GSYM ATKIN_LEHNER_BAR;
                  hecke_alpha_bar; hecke_beta_bar]);;

(* A function of level N is one of level N q, and so is its q-expansion.     *)
let X0NQ_HECKE_BAR_IN = prove
 (`!(k0:B ring) (hq:real->B) N q x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0) /\
        x IN ring_carrier(modular_function_field_bar k0 hq N)
        ==> x IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            laurent_qexpand k0 q x IN ring_carrier(modular_function_field_bar
                k0 hq (N * q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `x:((1->num)->B)#((1->num)->B)->bool`]
    HECKE_ALPHA_BAR_IN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `x:((1->num)->B)#((1->num)->B)->bool`]
    HECKE_BETA_BAR_IN) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_alpha_bar;
                  hecke_beta_bar] THEN
  SIMP_TAC[]);;

the_interface := mg_x0model_sumlaw_saved_interface;;
type_invention_error := mg_x0model_sumlaw_saved_tie;;
