(* ========================================================================= *)
(* Reduction of the degree-zero divisor classes of the q-expansion function  *)
(* fields at a valuation ring of the constants: the base.                    *)
(*                                                                           *)
(* A map r from the places of one function field to those of another         *)
(* induces the map frag_extend (frag_of o r) of divisors. The first section  *)
(* has what holds for all such maps: the induced map is a homomorphism of    *)
(* the divisor groups, it keeps degrees when r does, a constant r sends a    *)
(* divisor to a multiple of one place, and two maps that agree on a set of   *)
(* divisors generating the principal ones agree on all places or the first   *)
(* is constant, when the degree-zero classes are divisible and the places    *)
(* have degree 1 (CURVE_PLACE_MAPS_EQ_OR_CONST).                             *)
(*                                                                           *)
(* Then, for the reduction of q-expansions (laurent_reduction and            *)
(* reduction_qexp_mod_l of FLT/mg_g1_defs.ml): under the reduction inputs    *)
(* the chosen place reduction is one, principal divisors go to principal     *)
(* divisors, and the reduction is the homomorphism of the degree-zero        *)
(* classes that sends the class of d to the class of the image of d          *)
(* (LAURENT_REDUCTION, REDUCTION_QEXP_MOD_L).                                *)
(* Two definitions: the chosen place reduction and the pullback of divisor   *)
(* classes along the q-expansion Frobenius f(q) -> f(q^l) in characteristic  *)
(* l, with the theorem: the pullback after the pushforward is multiplication *)
(* by l.                                                                     *)
(* ========================================================================= *)

let mg_red_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobpush.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_nebentypus.ml";;
type_invention_error := false;;
needs "FLT/mf_primitiveform.ml";;
type_invention_error := false;;
needs "FLT/jonetatecomm.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepullbackdiff.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvedifftrace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/restrictscalars.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_alg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochart.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
needs "FLT/valuationroots_state.ml";;
type_invention_error := false;;
needs "FLT/dvrcharpolyslope.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jinvadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
type_invention_error := true;;

let mg_red_base_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An integer divisible by every positive number is 0.                       *)
(* ------------------------------------------------------------------------- *)

let INT_EQ_0_OF_ALL_NUM_DIVIDES = prove
 (`!a:int. (!n. ~(n = 0) ==> (&n:int) divides a) ==> a = &0`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `num_of_int(abs a) + 1`) THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Maps of places and the maps of divisors they induce.                      *)
(* ------------------------------------------------------------------------- *)

(* The image of a divisor is a divisor.                                      *)

let CURVE_PLACE_MAP_DIVISOR = prove
 (`!k1 l1 (h1:A->B) k2 l2 (h2:C->D) (r:(B->bool)->(D->bool)) d.
        (!w. curve_place (k1,l1) h1 w ==> curve_place (k2,l2) h2 (r w)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k1,l1) h1 w})
        ==> frag_extend (frag_of o r) d IN
            group_carrier(free_abelian_group {w | curve_place (k2,l2) h2 w})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `IMAGE (r:(B->bool)->(D->bool)) (frag_support d)` THEN
  REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN ASM_MESON_TAC[]);;

(* The induced map of divisors is a homomorphism.                            *)

let CURVE_PLACE_MAP_DIVISOR_HOMOMORPHISM = prove
 (`!k1 l1 (h1:A->B) k2 l2 (h2:C->D) (r:(B->bool)->(D->bool)).
        (!w. curve_place (k1,l1) h1 w ==> curve_place (k2,l2) h2 (r w))
        ==> group_homomorphism
             (free_abelian_group {w | curve_place (k1,l1) h1 w},
              free_abelian_group {w | curve_place (k2,l2) h2 w})
             (frag_extend (frag_of o r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k1:A ring`; `l1:B ring`; `h1:A->B`]
      CURVE_PLACE_MAP_DIVISOR) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FREE_ABELIAN_GROUP; FRAG_EXTEND_ADD]]);;

(* It keeps the degree when the map of places does.                          *)

let CURVE_PLACE_MAP_DIVISOR_DEGREE = prove
 (`!k1 l1 (h1:A->B) k2 l2 (h2:C->D) (r:(B->bool)->(D->bool)) d.
        (!w. curve_place (k1,l1) h1 w
             ==> curve_place_degree (k2,l2) h2 (r w) =
                 curve_place_degree (k1,l1) h1 w) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k1,l1) h1 w})
        ==> curve_divisor_degree (k2,l2) h2 (frag_extend (frag_of o r) d) =
            curve_divisor_degree (k1,l1) h1 d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_OF; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

(* A constant map of places, all places of degree 1: the image of a divisor  *)
(* is its degree times the one place.                                        *)

let CURVE_PLACE_MAP_CONST_DIVISOR = prove
 (`!k1 l1 (h1:A->B) (r:(B->bool)->C) p d.
        (!w w'. curve_place (k1,l1) h1 w /\ curve_place (k1,l1) h1 w'
                ==> r w = r w') /\
        (!w. curve_place (k1,l1) h1 w
             ==> curve_place_degree (k1,l1) h1 w = 1) /\
        curve_place (k1,l1) h1 p /\
        d IN group_carrier(free_abelian_group {w | curve_place (k1,l1) h1 w})
        ==> frag_extend (frag_of o r) d =
            frag_cmul (curve_divisor_degree (k1,l1) h1 d) (frag_of (r p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_OF; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE;
    X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place_degree (k1,l1) (h1:A->B) a = 1 /\
      (r:(B->bool)->C) a = r p`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_MESON_TAC[]; CONV_TAC FRAG_MODULE]]);;

(* Two maps of places that agree on a set s of divisors which generates the  *)
(* principal divisors: when the degree-zero classes are divisible and all    *)
(* places have degree 1, the maps agree on all places or the first one is    *)
(* constant.                                                                 *)

let CURVE_PLACE_MAPS_EQ_OR_CONST = prove
 (`!k l (h:A->B) (r1:(B->bool)->C) r2 s.
        field l /\
        curve_principal_divisors (k,l) h SUBSET
        group_carrier
         (subgroup_generated
           (free_abelian_group {w | curve_place (k,l) h w}) s) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             d IN s
             ==> frag_extend (frag_of o r1) d =
                 frag_extend (frag_of o r2) d) /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)
        ==> (!w. curve_place (k,l) h w ==> r1 w = r2 w) \/
            (!w w'. curve_place (k,l) h w /\ curve_place (k,l) h w'
                    ==> r1 w = r1 w')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. d IN curve_principal_divisors (k,l) (h:A->B)
        ==> frag_extend (frag_of o (r1:(B->bool)->C)) d =
            frag_extend (frag_of o r2) d`
  (LABEL_TAC "prin") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MATCH_MP_TAC(MESON[]
     `(!x:A. Q x ==> R x) ==> (!x. P x ==> Q x) ==> (!x. P x ==> R x)`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
    ASM_SIMP_TAC[CONJUNCT2 FREE_ABELIAN_GROUP; FRAG_EXTEND_0;
                 FRAG_EXTEND_NEG; FRAG_EXTEND_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> frag_extend (frag_of o (r1:(B->bool)->C)) d =
            frag_extend (frag_of o r2) d`
  (LABEL_TAC "deg0") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `c:C` THEN
    ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
    MATCH_MP_TAC INT_EQ_0_OF_ALL_NUM_DIVIDES THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`n:num`;
      `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        (curve_principal_divisors (k,l) h INTER
         {e | curve_divisor_degree (k,l) h e = &0}) d`]) THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool` MP_TAC) THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `e:(B->bool)frag` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "yeq")) MP_TAC) THEN
    USE_THEN "yeq" SUBST1_TAC THEN
    ASM_SIMP_TAC[CURVE_PIC0_POW_COSET] THEN
    SUBGOAL_THEN
     `frag_cmul (&n) e IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `e:(B->bool)frag`; `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; CONJUNCT2 FREE_ABELIAN_GROUP; IN_INTER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> USE_THEN "prin" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[FRAG_EXTEND_ADD; FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:C frag. dest_frag x c`) THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL] THEN
    DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC
     `dest_frag (frag_extend (frag_of o (r1:(B->bool)->C)) e) c -
      dest_frag (frag_extend (frag_of o (r2:(B->bool)->C)) e) c` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w'. curve_place (k,l) (h:A->B) w /\ curve_place (k,l) h w'
           ==> frag_sub (frag_of ((r1:(B->bool)->C) w)) (frag_of (r1 w')) =
               frag_sub (frag_of (r2 w)) (frag_of (r2 w'))`
  (LABEL_TAC "pq") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "deg0" (MP_TAC o SPEC
      `frag_sub (frag_of (w:B->bool)) (frag_of w')`) THEN
    REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                 INT_SUB_REFL] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (frag_of (w:B->bool)) UNION
                frag_support (frag_of (w':B->bool))` THEN
    REWRITE_TAC[FRAG_SUPPORT_SUB; FRAG_SUPPORT_OF; UNION_SUBSET;
                SING_SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!w. curve_place (k,l) (h:A->B) w ==> (r1:(B->bool)->C) w = r2 w` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> (r1:(B->bool)->C) w = r1 p`
   (fun th -> MESON_TAC[th]) THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "pq" (MP_TAC o SPECL [`w:B->bool`; `p:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
    `\x:C frag. dest_frag x ((r1:(B->bool)->C) p)`) THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* place_reduction_qexp_mod_l: the place reduction chosen in                 *)
(* laurent_reduction for the q-expansion fields of G at (v,m).               *)

let place_reduction_qexp_mod_l = new_definition
 `place_reduction_qexp_mod_l (k:B ring) (h:real->B)
    (v:B->bool,m:B->bool) (G:mat2->bool) =
        @r. is_laurent_place_reduction k h v
             (quotient_ring (subring_generated k v) m)
             (ring_coset (subring_generated k v) m)
             (qexp_function_field_c rational_field G)
             (qexp_function_field_c
               (quotient_ring (subring_generated k v) m) G) r`;;

(* qexp_frobenius_pullback_mod_l: the pullback of degree-zero divisor        *)
(* classes along f(q) -> f(q^l) (zero when the inputs fail; the companion of *)
(* qexp_frobenius_pushforward_mod_l of FLT/modcurve_qexpfrobpush.ml, as      *)
(* frobenius_pullback_modl of FLT/jzerofrobmodl.ml).                         *)

let qexp_frobenius_pullback_mod_l = new_definition
 `qexp_frobenius_pullback_mod_l (k:A ring) (G:mat2->bool) (l:num) =
        if qexp_frobenius_inputs_mod_l k G l
        then (\c. right_coset
                   (free_abelian_group
                     {v | curve_place (k,qexp_function_field_c k G)
                                      (laurent_const k) v})
                   (curve_principal_divisors (k,qexp_function_field_c k G)
                     (laurent_const k) INTER
                    {e | curve_divisor_degree (k,qexp_function_field_c k G)
                          (laurent_const k) e = &0})
                   (curve_divisor_pullback
                     (k,qexp_function_field_c k G,qexp_function_field_c k G)
                     (laurent_const k) (laurent_qexpand k l) (@d. d IN c)))
        else (\c. group_id(curve_pic0 (k,qexp_function_field_c k G)
                                     (laurent_const k)))`;;

(* ------------------------------------------------------------------------- *)
(* The reduction of q-expansions as a map of degree-zero classes.            *)
(* ------------------------------------------------------------------------- *)

(* A place reduction sends principal divisors to principal divisors when     *)
(* the principal divisors are generated by the integral ones.                *)

let IS_LAURENT_PLACE_REDUCTION_PRINCIPAL = prove
 (`!(L:B ring) (h:real->B) v (kb:C ring) pr f0 fb r.
        field fb /\ ring_0 fb = ring_0 (laurent_field kb) /\
        is_laurent_place_reduction L h v kb pr f0 fb r /\
        laurent_principal_generated_by_integral L h v kb pr f0 fb
        ==> !d. d IN curve_principal_divisors
                      (L,laurent_base_change (rational_field,L) h f0)
                      (laurent_const L)
                ==> frag_extend (frag_of o r) d IN
                    curve_principal_divisors (kb,fb) (laurent_const kb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_laurent_place_reduction]) THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [laurent_principal_generated_by_integral]) THEN
  REWRITE_TAC[SUBSET] THEN
  MATCH_MP_TAC(MESON[]
   `(!x:A. Q x ==> R x) ==> (!x. P x ==> Q x) ==> (!x. P x ==> R x)`) THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
  SUBGOAL_THEN
   `curve_principal_divisors (kb,fb) (laurent_const kb) subgroup_of
    free_abelian_group
     {w | curve_place (kb:C ring,fb) (laurent_const kb) w}`
  MP_TAC THENL
   [ASM_SIMP_TAC[CURVE_PRINCIPAL_DIVISORS_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; CONJUNCT2 FREE_ABELIAN_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FRAG_EXTEND_0; FRAG_EXTEND_NEG; FRAG_EXTEND_ADD] THEN
  X_GEN_TAC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  REWRITE_TAC[laurent_integral_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN
     `y:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`L:B ring`;
      `laurent_base_change (rational_field,L) (h:real->B) f0`;
      `laurent_const (L:B ring)`] CURVE_PLACE_MAP_DIVISOR) THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `laurent_coeffmap (L:B ring,kb:C ring) pr y` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Under the inputs the chosen map is a place reduction, and the reduction   *)
(* is a homomorphism of the degree-zero classes that sends the class of d    *)
(* to the class of the image of d.                                           *)

let LAURENT_REDUCTION = prove
 (`!(L:B ring) (h:real->B) v (kb:C ring) pr f0 fb.
        field (laurent_base_change (rational_field,L) h f0) /\
        field fb /\ ring_0 fb = ring_0 (laurent_field kb) /\
        laurent_reduction_inputs L h v kb pr f0 fb
        ==> is_laurent_place_reduction L h v kb pr f0 fb
             (@r. is_laurent_place_reduction L h v kb pr f0 fb r) /\
            group_homomorphism
             (curve_pic0 (L,laurent_base_change (rational_field,L) h f0)
                         (laurent_const L),
              curve_pic0 (kb,fb) (laurent_const kb))
             (laurent_reduction L h v kb pr f0 fb) /\
            (!d. d IN group_carrier
                       (free_abelian_group
                         {w | curve_place
                               (L,laurent_base_change (rational_field,L) h f0)
                               (laurent_const L) w}) /\
                 curve_divisor_degree
                  (L,laurent_base_change (rational_field,L) h f0)
                  (laurent_const L) d = &0
                 ==> laurent_reduction L h v kb pr f0 fb
                      (right_coset
                        (free_abelian_group
                          {w | curve_place
                                (L,laurent_base_change (rational_field,L) h
                                     f0)
                                (laurent_const L) w})
                        (curve_principal_divisors
                          (L,laurent_base_change (rational_field,L) h f0)
                          (laurent_const L) INTER
                         {e | curve_divisor_degree
                               (L,laurent_base_change (rational_field,L) h f0)
                               (laurent_const L) e = &0}) d) =
                     right_coset
                      (free_abelian_group
                        {q | curve_place (kb,fb) (laurent_const kb) q})
                      (curve_principal_divisors (kb,fb) (laurent_const kb)
                       INTER
                       {e | curve_divisor_degree (kb,fb) (laurent_const kb)
                             e = &0})
                      (frag_extend
                        (frag_of o
                         (@r. is_laurent_place_reduction L h v kb pr f0 fb r))
                        d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [laurent_reduction_inputs]) THEN
  ABBREV_TAC
   `r0 = @r. is_laurent_place_reduction (L:B ring) h v (kb:C ring)
               pr f0 fb r` THEN
  SUBGOAL_THEN
   `is_laurent_place_reduction (L:B ring) h v (kb:C ring) pr f0 fb r0`
  ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_laurent_place_reduction]) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `laurent_base_change (rational_field,L) (h:real->B) f0`;
    `laurent_const (L:B ring)`; `kb:C ring`;
    `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `laurent_const (kb:C ring)`;
    `frag_extend
      (frag_of o
       (r0:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->C)#((1->num)->C)->bool)->bool)))`]
   CURVE_PIC0_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_MAP_DIVISOR_HOMOMORPHISM THEN ASM_SIMP_TAC[];
      X_GEN_TAC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`L:B ring`; `laurent_base_change (rational_field,L) (h:real->B) f0`;
        `laurent_const (L:B ring)`; `kb:C ring`;
        `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
        `laurent_const (kb:C ring)`;
        `r0:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->C)#((1->num)->C)->bool)->bool)`;
        `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_PLACE_MAP_DIVISOR_DEGREE) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`L:B ring`; `h:real->B`; `v:B->bool`; `kb:C ring`; `pr:B->C`;
        `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
        `fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
        `r0:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->C)#((1->num)->C)->bool)->bool)`]
       IS_LAURENT_PLACE_REDUCTION_PRINCIPAL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_reduction (L:B ring) h v (kb:C ring) pr f0 fb =
    \c. right_coset
         (free_abelian_group {q | curve_place (kb,fb) (laurent_const kb) q})
         (curve_principal_divisors (kb,fb) (laurent_const kb) INTER
          {e | curve_divisor_degree (kb,fb) (laurent_const kb) e = &0})
         (frag_extend (frag_of o r0) (@d. d IN c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; laurent_reduction] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* The same for the q-expansion fields of G at a valuation ring v with       *)
(* maximal ideal m.                                                          *)

let REDUCTION_QEXP_MOD_L = prove
 (`!(k:B ring) (h:real->B) v m G.
        field k /\ maximal_ideal (subring_generated k v) m /\
        reduction_inputs_qexp_mod_l k h (v,m) G
        ==> is_laurent_place_reduction k h v
             (quotient_ring (subring_generated k v) m)
             (ring_coset (subring_generated k v) m)
             (qexp_function_field_c rational_field G)
             (qexp_function_field_c
               (quotient_ring (subring_generated k v) m) G)
             (place_reduction_qexp_mod_l k h (v,m) G) /\
            group_homomorphism
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G))
               (laurent_const k),
              curve_pic0
               (quotient_ring (subring_generated k v) m,
                qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G)
               (laurent_const (quotient_ring (subring_generated k v) m)))
             (reduction_qexp_mod_l k h (v,m) G) /\
            (!d. d IN group_carrier
                       (free_abelian_group
                         {w | curve_place
                               (k,laurent_base_change (rational_field,k) h
                                    (qexp_function_field_c rational_field G))
                               (laurent_const k) w}) /\
                 curve_divisor_degree
                  (k,laurent_base_change (rational_field,k) h
                       (qexp_function_field_c rational_field G))
                  (laurent_const k) d = &0
                 ==> reduction_qexp_mod_l k h (v,m) G
                      (right_coset
                        (free_abelian_group
                          {w | curve_place
                                (k,laurent_base_change (rational_field,k) h
                                     (qexp_function_field_c rational_field G))
                                (laurent_const k) w})
                        (curve_principal_divisors
                          (k,laurent_base_change (rational_field,k) h
                               (qexp_function_field_c rational_field G))
                          (laurent_const k) INTER
                         {e | curve_divisor_degree
                               (k,laurent_base_change (rational_field,k) h
                                    (qexp_function_field_c rational_field G))
                               (laurent_const k) e = &0}) d) =
                     right_coset
                      (free_abelian_group
                        {q | curve_place
                              (quotient_ring (subring_generated k v) m,
                               qexp_function_field_c
                                 (quotient_ring (subring_generated k v) m) G)
                              (laurent_const
                                (quotient_ring (subring_generated k v) m)) q})
                      (curve_principal_divisors
                        (quotient_ring (subring_generated k v) m,
                         qexp_function_field_c
                           (quotient_ring (subring_generated k v) m) G)
                        (laurent_const
                          (quotient_ring (subring_generated k v) m)) INTER
                       {e | curve_divisor_degree
                             (quotient_ring (subring_generated k v) m,
                              qexp_function_field_c
                                (quotient_ring (subring_generated k v) m) G)
                             (laurent_const
                               (quotient_ring (subring_generated k v) m))
                             e = &0})
                      (frag_extend
                        (frag_of o place_reduction_qexp_mod_l k h (v,m) G)
                        d))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[reduction_qexp_mod_l; place_reduction_qexp_mod_l;
              reduction_inputs_qexp_mod_l] THEN
  STRIP_TAC THEN MATCH_MP_TAC LAURENT_REDUCTION THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  REWRITE_TAC[laurent_base_change; QEXP_FUNCTION_FIELD_C] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
               CONJUNCT2 SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion field of G over an algebraic closure k of the rationals   *)
(* (G of finite index with the translation): the base change of the          *)
(* rational field is the field over k, it is a curve over k with j           *)
(* transcendental and the field finite over k(j), its places have degree 1   *)
(* and its degree-zero classes are divisible.                                *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_BAR_CURVE_FACTS = prove
 (`!(k:B ring) (h:real->B) G.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> field k /\ ring_homomorphism (rational_field,k) h /\
            ring_char k = 0 /\
            laurent_base_change (rational_field,k) h
              (qexp_function_field_c rational_field G) =
            qexp_function_field_c k G /\
            field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            modular_jq k IN ring_carrier(qexp_function_field_c k G) /\
            transcendental_over (k,qexp_function_field_c k G)
              (laurent_const k) (modular_jq k) /\
            finite_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I /\
            curve_over (k,qexp_function_field_c k G) (laurent_const k) /\
            (!w. curve_place (k,qexp_function_field_c k G) (laurent_const k) w
                 ==> curve_place_degree (k,qexp_function_field_c k G)
                       (laurent_const k) w = 1) /\
            (!n x. ~(n = 0) /\
                   x IN group_carrier
                         (curve_pic0 (k,qexp_function_field_c k G)
                                     (laurent_const k))
                   ==> ?y. y IN group_carrier
                                 (curve_pic0 (k,qexp_function_field_c k G)
                                             (laurent_const k)) /\
                           group_pow
                            (curve_pic0 (k,qexp_function_field_c k G)
                                        (laurent_const k)) y n = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,qexp_function_field_c k G) (laurent_const (k:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k,qexp_function_field_c k G) (laurent_const (k:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `modular_jq (k:B ring)` THEN
    ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,qexp_function_field_c k G) (laurent_const (k:B ring)) w
        ==> curve_place_degree (k,qexp_function_field_c k G)
              (laurent_const k) w = 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `curve_over (k,qexp_function_field_c k G) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[curve_over] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `modular_jq (k:B ring)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic l: the pullback along the q-expansion Frobenius after the  *)
(* pushforward is multiplication by l on the degree-zero classes.            *)
(* ------------------------------------------------------------------------- *)

let QEXP_FROBENIUS_PULLBACK_PUSHFORWARD_MOD_L_OF_TRANSCENDENTAL = prove
 (`!(k:A ring) (G:mat2->bool) l y.
        algebraically_closed_field k /\ prime l /\ ring_char k = l /\
        (?x. transcendental_over (k,qexp_function_field_c k G)
                                 (laurent_const k) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c k G)
                (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
               qexp_function_field_c k G) I) /\
        y IN group_carrier
              (curve_pic0 (k,qexp_function_field_c k G) (laurent_const k))
        ==> qexp_frobenius_pullback_mod_l k G l
             (qexp_frobenius_pushforward_mod_l k G l y) =
            group_pow
             (curve_pic0 (k,qexp_function_field_c k G) (laurent_const k))
             y l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `l:num`]
    QEXP_FROBENIUS_INPUTS_MOD_L_AND_FINRANK_ALONG_OF_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[qexp_frobenius_pullback_mod_l;
                  qexp_frobenius_pushforward_mod_l] THEN
  MP_TAC(ISPECL [`k:A ring`; `qexp_function_field_c (k:A ring) G`;
                 `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) l`;
                 `l:num`] CURVE_FROBENIUS_TYPE_ENDO_PIC0) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `l:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `y:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool` o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

the_interface := mg_red_base_saved_interface;;
type_invention_error := mg_red_base_saved_tie;;
