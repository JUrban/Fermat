(* ========================================================================= *)
(* THE DECOMPOSITION GROUP OF A PLACE OVER q ACTING ON THE COVERING OF       *)
(* X_0(N q) BY TWO CHARTS.                                                   *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals (through hq), (v,m) a         *)
(* valuation ring of k0 over the prime q with residue map red into k, and    *)
(* sp a place specialization of level N. The places W of the function field  *)
(* of X_0(N q) over k0 have two reductions R1 W, R2 W, places of the         *)
(* function field of X_0(N) over k; the domains of the two charts are        *)
(*   D1 = the places of strict first kind and the set x0nq_fixed_dom_fst,    *)
(*   D2 = the places of strict second kind and the set x0nq_fixed_dom_snd.   *)
(* An automorphism sg of k0 over the rationals acts on functions through     *)
(* their coefficients and on places by images.                               *)
(* ========================================================================= *)

let mg_x0inst_galois_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_doms.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_charts.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_gluegalois.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/valuation_dim.ml";;
type_invention_error := false;;
needs "FLT/placespecfrobpow.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/localfield_tame.ml";;
type_invention_error := false;;
needs "FLT/qbarfrobpowinertia.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/jzeroopenstab.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/mfbarcoeff.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_mwflplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := true;;

let mg_x0inst_galois_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Iterated composition with f, started at the identity, is the iterate      *)
(* of f.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ITER_COMPOSE_I = prove
 (`!(f:A->A) n. ITER n (\h. f o h) I = ITER n f`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; FUN_EQ_THM; o_THM; I_THM]);;

let ITER_COMM = prove
 (`!(f:A->A) n x. f (ITER n f x) = ITER n f (f x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of an automorphism of k0 over the rationals fixes the *)
(* series with rational coefficients.                                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_RATIONAL_FIXED = prove
 (`!(k0:B ring) (hq:real->B) sg y.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ring_homomorphism(k0,k0) sg /\
        (!c. c IN ring_carrier rational_field ==> sg(hq c) = hq c) /\
        y IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (k0,k0) sg
              (laurent_coeffmap (rational_field,k0) hq y) =
            laurent_coeffmap (rational_field,k0) hq y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `k0:B ring`; `hq:real->B`;
    `y:((1->num)->real)#((1->num)->real)->bool`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k0:B ring`; `sg:B->B`;
    `laurent_coeffmap (rational_field,k0:B ring) hq y`]
   LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k0:B ring` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient maps of the automorphisms of k0 act on the places of the  *)
(* function field of level n: places go to places, and the action of a       *)
(* composition is the composition of the actions.                            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP = prove
 (`!(k0:B ring) (hq:real->B) n.
        field k0 /\ ring_homomorphism(rational_field,k0) hq
        ==> (!sg W. ring_automorphism k0 sg /\
                    curve_place (k0,modular_function_field_bar k0 hq n)
                                (laurent_const k0) W
                    ==> curve_place (k0,modular_function_field_bar k0 hq n)
                                    (laurent_const k0)
                                    (IMAGE (laurent_coeffmap (k0,k0) sg) W)) /\
            (!a b W. ring_automorphism k0 a /\ ring_automorphism k0 b /\
                     curve_place (k0,modular_function_field_bar k0 hq n)
                                 (laurent_const k0) W
                     ==> IMAGE (laurent_coeffmap (k0,k0) (a o b)) W =
                         IMAGE (laurent_coeffmap (k0,k0) a)
                               (IMAGE (laurent_coeffmap (k0,k0) b) W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `sg:B->B` THEN
    ASM_SIMP_TAC[REWRITE_RULE[GSYM modular_function_field_bar]
                  LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_EPIMORPHISM;
                  ring_epimorphism];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k0,k0) (a:B->B) /\ ring_homomorphism(k0,k0) (b:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_EPIMORPHISM;
                  ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
    ring_carrier(laurent_field k0)`
  MP_TAC THENL
   [UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq n)
                  (laurent_const k0) W` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o; SUBSET] THEN DISCH_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
  ONCE_REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `b:B->B`;
                 `z:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP) THEN
  ASM_SIMP_TAC[laurent_coeffmap; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* A place specialization under a power of a Frobenius element times an      *)
(* element of inertia: the place moved by ITER j fr o ti specializes to the  *)
(* j-th iterate of the Frobenius map on places (the laws of inertia and of   *)
(* Frobenius of a place specialization, by induction on j).                  *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_SP_ITER_FROBENIUS_O_INERTIA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic fr ti j U.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        place_specialization k k0 hq N q v m red sp sppic /\
        is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
        ti IN group_carrier(inertia_group (rational_field,k0) hq
                              (subring_generated k0 v) m) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U
        ==> ring_automorphism k0 (ITER j fr o ti) /\
            sp (IMAGE (laurent_coeffmap (k0,k0) (ITER j fr o ti)) U) =
            ITER j (frob_on_places_geom_level k q N) (sp U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[place_spec_d6_inertia;
                              place_spec_d6_frobenius]) THEN
  SUBGOAL_THEN
   `ring_automorphism k0 (fr:B->B) /\ ring_automorphism k0 (ti:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IS_FROBENIUS_AT_IMP_RING_AUTOMORPHISM;
                  INERTIA_GROUP_IMP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j W. curve_place (k0,modular_function_field_bar k0 hq N)
                      (laurent_const k0) W
          ==> ring_automorphism k0 (ITER j (fr:B->B) o ti) /\
              sp (IMAGE (laurent_coeffmap (k0,k0) (ITER j fr o ti)) W) =
              ITER j (frob_on_places_geom_level (k:A ring) q N) (sp W)`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ITER 0 (fr:B->B) o (ti:B->B) = ti` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER]; ALL_TAC] THEN
    ASM_SIMP_TAC[ITER];
    ALL_TAC] THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ITER (SUC j) (fr:B->B) o (ti:B->B) = fr o (ITER j fr o ti)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_AUTOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ITER]);;

(* ------------------------------------------------------------------------- *)
(* An element sg of the decomposition group moves a given place W of the     *)
(* function field of level n as a power of a Frobenius element times an      *)
(* element of inertia does: W is fixed by the automorphisms that fix a       *)
(* subfield e of finite degree, and on e the element sg agrees with          *)
(* ITER j fr o ti (QBAR_FROBENIUS_POW_MUL_INERTIA_FIXING).                   *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_PLACE_FROBENIUS_POW = prove
 (`!(k0:B ring) (hq:real->B) n q v m sg W.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ valuation_lies_over k0 (v,m) q /\ ~(n = 0) /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        curve_place (k0,modular_function_field_bar k0 hq n)
                    (laurent_const k0) W
        ==> ?j fr ti.
              is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
              ti IN group_carrier(inertia_group (rational_field,k0) hq
                                    (subring_generated k0 v) m) /\
              ring_automorphism k0 (ITER j fr o ti) /\
              IMAGE (laurent_coeffmap (k0,k0) sg) W =
              IMAGE (laurent_coeffmap (k0,k0) (ITER j fr o ti)) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(rational_field,subfield_generated k0 {}) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_RATIONAL_FIELD;
                 FIELD_SUBFIELD_GENERATED] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k0 {},k0) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_CHAR_0_GALOIS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`hq:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k0:B ring) {}`; `k0:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `decomposition_group (rational_field,k0) (hq:real->B) m =
    decomposition_group (subfield_generated k0 {},k0) I m /\
    inertia_group (rational_field,k0) hq (subring_generated k0 v) m =
    inertia_group (subfield_generated k0 {},k0) I (subring_generated k0 v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[decomposition_group; inertia_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`; `m:B->bool`]
    QBAR_IS_FROBENIUS_AT_RATIONAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `fr:B->B`) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_EXISTS_FINITE_PLACE_FIXING_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fixW"))))) THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated k0 {},subfield_generated k0 e)
                    (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hq:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k0:B ring) {}`;
                   `subfield_generated (k0:B ring) e`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[IMAGE_I; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`subfield_generated (k0:B ring) {}`; `k0:B ring`;
                   `ring_carrier(subfield_generated (k0:B ring) e)`; `I:B->B`]
      RING_MONOMORPHISM_INTO_SUBRING) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension];
      UNDISCH_TAC
       `field_extension (rational_field,subfield_generated k0 e)
                        (hq:real->B)` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* Everything over the prime subfield.                                   *)
  UNDISCH_TAC `is_frobenius_at (rational_field,k0) hq (v,m) q (fr:B->B)` THEN
  UNDISCH_TAC
   `sg IN group_carrier(decomposition_group (rational_field,k0)
                          (hq:real->B) m)` THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `fr IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    sg IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`fr IN group_carrier
              (decomposition_group(subfield_generated k0 {},k0) (I:B->B) m)`;
      `sg IN group_carrier
              (decomposition_group(subfield_generated k0 {},k0)
                 (I:B->B) m)`] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `q:num`; `v:B->bool`; `m:B->bool`; `fr:B->B`;
                 `sg:B->B`; `e:B->bool`]
    QBAR_FROBENIUS_POW_MUL_INERTIA_FIXING) THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `ti:B->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))) THEN
  SUBGOAL_THEN
   `ti IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ti IN group_carrier
             (inertia_group(subfield_generated k0 {},k0) (I:B->B)
                (subring_generated k0 v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k0 {},k0) (I:B->B))
      (group_pow (galois_group(subfield_generated k0 {},k0) I) fr j) ti IN
    group_carrier(galois_group(subfield_generated k0 {},k0) I)`
  (LABEL_TAC "a1") THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k0 {},k0) (I:B->B))
     (group_inv (galois_group(subfield_generated k0 {},k0) I)
       (group_mul (galois_group(subfield_generated k0 {},k0) I)
          (group_pow (galois_group(subfield_generated k0 {},k0) I) fr j) ti))
     sg IN
    group_carrier(galois_group(subfield_generated k0 {},k0) I)`
  (LABEL_TAC "a2") THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated k0 {},k0) (I:B->B)) fr j =
    ITER j fr`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated k0 {},k0) (I:B->B)`;
                   `fr:B->B`; `j:num`] GROUP_POW_FUNCTION_GROUP) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; ITER_COMPOSE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ITER j fr o ti) IN
    group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    (inverse (ITER j fr o ti) o sg) IN
    group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    (!c. c IN e ==> (inverse (ITER j (fr:B->B) o ti) o sg) c = c)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "fix" MP_TAC THEN REMOVE_THEN "a2" MP_TAC THEN
    REMOVE_THEN "a1" MP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism k0 (ITER j (fr:B->B) o ti) /\
    (ITER j (fr:B->B) o ti) permutes ring_carrier k0 /\
    ring_automorphism k0 (inverse (ITER j (fr:B->B) o ti) o sg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `fr:B->B`; `ti:B->B`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(sg:B->B) = (ITER j fr o (ti:B->B)) o (inverse (ITER j fr o ti) o sg)`
   (fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV) [th])
  THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ITER j (fr:B->B) o (ti:B->B)`;
    `inverse (ITER j (fr:B->B) o (ti:B->B)) o (sg:B->B)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN USE_THEN "fixW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The restrictions of a place of level N q along the two degeneracy maps    *)
(* are places of level N (the maps are finite for q prime).                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_RESTRICT_PLACES = prove
 (`!(k0:B ring) (hq:real->B) N q W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_alpha_bar k0 N q x IN W} /\
            curve_place (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN W}`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
        UNDISCH_TAC
         `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W` THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]];
      REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
        UNDISCH_TAC
         `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W` THEN
        REWRITE_TAC[curve_place; o_THM; hecke_beta_bar] THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ]];
      REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Both reductions of a place of level N q under an element of the           *)
(* decomposition group: they move by one and the same iterate of the         *)
(* Frobenius map on the places of the residue curve.                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_REDUCE_DECOMPOSITION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic sg W.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> ?j. place_spec_reduce_fst k0 hq N q sp
                  (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
                ITER j (frob_on_places_geom_level k q N)
                       (place_spec_reduce_fst k0 hq N q sp W) /\
                place_spec_reduce_snd k0 hq N q sp
                  (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
                ITER j (frob_on_places_geom_level k q N)
                       (place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  SUBGOAL_THEN `~(N * q = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`; `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   QBAR_DECOMPOSITION_GROUP_PLACE_FROBENIUS_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `fr:B->B`
    (X_CHOOSE_THEN `ti:B->B` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `j:num` THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
    ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `ITER j (fr:B->B) o (ti:B->B)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   HECKE_ALPHA_BAR_RESTRICT_COEFFMAP) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `ITER j (fr:B->B) o (ti:B->B)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   HECKE_BETA_BAR_RESTRICT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(INST
     [`{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
            hecke_alpha_bar k0 N q x IN W}`,
      `U:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     (SPEC_ALL PLACE_SPEC_SP_ITER_FROBENIUS_O_INERTIA)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(INST
     [`{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
            hecke_beta_bar k0 N q x IN W}`,
      `U:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     (SPEC_ALL PLACE_SPEC_SP_ITER_FROBENIUS_O_INERTIA)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on the places of the residue curve (the function field  *)
(* of X_0(N) over an algebraically closed field k of characteristic q): it   *)
(* is the image under the arithmetic Frobenius automorphism, so it maps      *)
(* places to places                                                          *)
(* and is one to one; it keeps the affine places, and the supersingular      *)
(* places in both directions (they are finitely many).                       *)
(* ------------------------------------------------------------------------- *)

let X0_FROB_ON_PLACES_FACTS = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> (!y. curve_place (k,x0_function_field k N) (laurent_const k) y
                 ==> curve_place (k,x0_function_field k N) (laurent_const k)
                       (frob_on_places_geom_level k q N y) /\
                     frob_on_places_geom_level k q N y =
                     IMAGE (FST(arith_frob_c k q N)) y /\
                     (is_affine_geom_place k N
                        (frob_on_places_geom_level k q N y) <=>
                      is_affine_geom_place k N y) /\
                     (frob_on_places_geom_level k q N y IN ss_places q N k <=>
                      y IN ss_places q N k)) /\
            (!y y'. curve_place (k,x0_function_field k N) (laurent_const k)
                                y /\
                    curve_place (k,x0_function_field k N) (laurent_const k)
                                y' /\
                    frob_on_places_geom_level k q N y =
                    frob_on_places_geom_level k q N y'
                    ==> y = y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring) /\ field k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                  algebraically_closed_field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. FST(arith_frob_c (k:A ring) q N) x = FST(arith_frob_c k q N) y <=>
          x = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[PERMUTES_INJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. IMAGE (FST(arith_frob_c (k:A ring) q N)) s =
          IMAGE (FST(arith_frob_c k q N)) t ==> s = t`
  ASSUME_TAC THENL [ASM_MESON_TAC[INJECTIVE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (k,x0_function_field k N) (laurent_const k) y
        ==> frob_on_places_geom_level (k:A ring) q N y =
            IMAGE (FST(arith_frob_c k q N)) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `SND(arith_frob_c (k:A ring) q N)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IS_AFFINE_GEOM_PLACE; IN_IMAGE] THEN
    ASM_SMT_TAC[ARITH_FROB_C_JQ; ARITH_FROB_C_JQN];
    EQ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN MATCH_MP_TAC ARITH_FROB_C_SMUL_MEM_SS_PLACES THEN
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ss_places q N (k:A ring)`;
      `IMAGE (FST(arith_frob_c (k:A ring) q N))`]
     SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SS_PLACES_FINITE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC ARITH_FROB_C_SMUL_MEM_SS_PLACES THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (FST(arith_frob_c (k:A ring) q N))
            (y:(((1->num)->A)#((1->num)->A)->bool)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let X0_FROB_ON_PLACES_ITER_FACTS = prove
 (`!(k:A ring) q N j.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> (!y. curve_place (k,x0_function_field k N) (laurent_const k) y
                 ==> curve_place (k,x0_function_field k N) (laurent_const k)
                       (ITER j (frob_on_places_geom_level k q N) y) /\
                     (is_affine_geom_place k N
                        (ITER j (frob_on_places_geom_level k q N) y) <=>
                      is_affine_geom_place k N y) /\
                     (ITER j (frob_on_places_geom_level k q N) y IN
                      ss_places q N k <=>
                      y IN ss_places q N k)) /\
            (!y y'. curve_place (k,x0_function_field k N) (laurent_const k)
                                y /\
                    curve_place (k,x0_function_field k N) (laurent_const k)
                                y' /\
                    ITER j (frob_on_places_geom_level k q N) y =
                    ITER j (frob_on_places_geom_level k q N) y'
                    ==> y = y')`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] X0_FROB_ON_PLACES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL [SIMP_TAC[]; ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN ASM_SMT_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The relations "the Frobenius map sends y to y'" (in both orientations of  *)
(* the equation) and "the square of the Frobenius map fixes y" are kept by   *)
(* an iterate of the Frobenius map.                                          *)
(* ------------------------------------------------------------------------- *)

let X0_FROB_ON_PLACES_ITER_EQ = prove
 (`!(k:A ring) q N j y y'.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        curve_place (k,x0_function_field k N) (laurent_const k) y'
        ==> (frob_on_places_geom_level k q N
               (ITER j (frob_on_places_geom_level k q N) y) =
             ITER j (frob_on_places_geom_level k q N) y' <=>
             frob_on_places_geom_level k q N y = y') /\
            (frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N
                (ITER j (frob_on_places_geom_level k q N) y)) =
             ITER j (frob_on_places_geom_level k q N) y <=>
             frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N y) = y) /\
            (ITER j (frob_on_places_geom_level k q N) y' =
             frob_on_places_geom_level k q N
               (ITER j (frob_on_places_geom_level k q N) y) <=>
             y' = frob_on_places_geom_level k q N y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. curve_place (k,x0_function_field k N) (laurent_const k) z
        ==> curve_place (k:A ring,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] X0_FROB_ON_PLACES_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `j:num`]
    X0_FROB_ON_PLACES_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ITER_COMM] THEN
  REPEAT CONJ_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Orders, values and membership at the image of a place under the           *)
(* coefficient map of an automorphism sg of k0 (the places of the function   *)
(* field over an algebraically closed k0 have degree 1).                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_COEFFMAP_TRANSPORT = prove
 (`!(k0:B ring) (hq:real->B) n sg W f.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
        ring_automorphism k0 sg /\
        curve_place (k0,modular_function_field_bar k0 hq n)
                    (laurent_const k0) W /\
        f IN ring_carrier(modular_function_field_bar k0 hq n)
        ==> laurent_coeffmap (k0,k0) sg f IN
            ring_carrier(modular_function_field_bar k0 hq n) /\
            curve_ord (modular_function_field_bar k0 hq n)
              (IMAGE (laurent_coeffmap (k0,k0) sg) W)
              (laurent_coeffmap (k0,k0) sg f) =
            curve_ord (modular_function_field_bar k0 hq n) W f /\
            curve_eval (k0,modular_function_field_bar k0 hq n)
              (laurent_const k0) (IMAGE (laurent_coeffmap (k0,k0) sg) W)
              (laurent_coeffmap (k0,k0) sg f) =
            sg(curve_eval (k0,modular_function_field_bar k0 hq n)
                 (laurent_const k0) W f) /\
            (laurent_coeffmap (k0,k0) sg f IN
             IMAGE (laurent_coeffmap (k0,k0) sg) W <=> f IN W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k0,k0) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> laurent_coeffmap (k0:B ring,k0) sg (laurent_const k0 c) =
            laurent_const k0 (sg c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN W ==> z IN ring_carrier(laurent_field (k0:B ring))) /\
    f IN ring_carrier(laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq n)
                  (laurent_const k0) W` THEN
    UNDISCH_TAC
     `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq n)` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`; `sg:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq n`;
      `laurent_const (k0:B ring)`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_EVAL_IMAGE THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE];
    EQ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `f:((1->num)->B)#((1->num)->B)->bool = x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `sg:B->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The side of a place at a cusp under the decomposition group. For two      *)
(* functions jf, tf fixed by the coefficient map of sg: if jf - a has order  *)
(* <= 0 at W for every a in v, and tf has at W a value t0 in v with residue  *)
(* 1, then the same holds at the image of W (with the value sg t0).          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SIDE_COEFFMAP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) n v m (red:B->A) sg W jf tf.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
        valuation_subring k0 v /\ maximal_ideal (subring_generated k0 v) m /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        curve_place (k0,modular_function_field_bar k0 hq n)
                    (laurent_const k0) W /\
        jf IN ring_carrier(modular_function_field_bar k0 hq n) /\
        tf IN ring_carrier(modular_function_field_bar k0 hq n) /\
        laurent_coeffmap (k0,k0) sg jf = jf /\
        laurent_coeffmap (k0,k0) sg tf = tf /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq n) W
                   (ring_sub (modular_function_field_bar k0 hq n) jf
                      (laurent_const k0 a)) <= &0) /\
        (?t0. t0 IN v /\ red t0 = ring_1 k /\ tf IN W /\
              (tf = laurent_const k0 t0 \/
               &0 < curve_ord (modular_function_field_bar k0 hq n) W
                      (ring_sub (modular_function_field_bar k0 hq n) tf
                         (laurent_const k0 t0))))
        ==> (!a. a IN v
                 ==> curve_ord (modular_function_field_bar k0 hq n)
                       (IMAGE (laurent_coeffmap (k0,k0) sg) W)
                       (ring_sub (modular_function_field_bar k0 hq n) jf
                          (laurent_const k0 a)) <= &0) /\
            (?t0. t0 IN v /\ red t0 = ring_1 k /\
                  tf IN IMAGE (laurent_coeffmap (k0,k0) sg) W /\
                  (tf = laurent_const k0 t0 \/
                   &0 < curve_ord (modular_function_field_bar k0 hq n)
                          (IMAGE (laurent_coeffmap (k0,k0) sg) W)
                          (ring_sub (modular_function_field_bar k0 hq n) tf
                             (laurent_const k0 t0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c:B. c IN v ==> c IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN v
        ==> laurent_const k0 c IN
            ring_carrier(modular_function_field_bar (k0:B ring) hq n) /\
            laurent_coeffmap (k0,k0) sg (laurent_const k0 c) =
            laurent_const k0 (sg c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k0,modular_function_field_bar k0 hq n)
                          (laurent_const (k0:B ring))` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`; `sg:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar (k0:B ring) hq n,
      modular_function_field_bar k0 hq n) (laurent_coeffmap (k0,k0) sg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* The order of f0 - c at W is the order of f0 - sg c at the image.      *)
  SUBGOAL_THEN
   `!f0 c. f0 IN ring_carrier(modular_function_field_bar (k0:B ring) hq n) /\
           laurent_coeffmap (k0,k0) sg f0 = f0 /\ c IN v
           ==> curve_ord (modular_function_field_bar k0 hq n)
                 (IMAGE (laurent_coeffmap (k0,k0) sg) W)
                 (ring_sub (modular_function_field_bar k0 hq n) f0
                    (laurent_const k0 (sg c))) =
               curve_ord (modular_function_field_bar k0 hq n) W
                 (ring_sub (modular_function_field_bar k0 hq n) f0
                    (laurent_const k0 c))`
  (LABEL_TAC "ord") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `n:num`; `sg:B->B`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_sub (modular_function_field_bar (k0:B ring) hq n) f0
                (laurent_const k0 c)`]
     MODULAR_FUNCTION_FIELD_BAR_COEFFMAP_TRANSPORT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq n`;
      `modular_function_field_bar (k0:B ring) hq n`;
      `laurent_coeffmap (k0:B ring,k0) sg`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`f0:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_const (k0:B ring) c`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a'. a' IN v /\ (sg:B->B) a' = a`
     (X_CHOOSE_THEN `a':B` STRIP_ASSUME_TAC)
    THENL
     [UNDISCH_TAC `ring_automorphism k0 (sg:B->B)` THEN
      REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "ord" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t0:B`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
  EXISTS_TAC `(sg:B->B) t0` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(red:B->A) (ring_1 k0) = ring_1 k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                     `red:B->A`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`;
                   `red:B->A`] VALUATION_SUBRING_RESIDUE_MAP_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`(sg:B->B) t0`; `ring_1 (k0:B ring)`] th) THEN
      MP_TAC(SPECL [`t0:B`; `ring_1 (k0:B ring)`] th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub k0 ((sg:B->B) t0) (ring_1 k0) =
      sg (ring_sub k0 t0 (ring_1 k0))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_1; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `tf:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [DISJ1_TAC THEN ASM_SMT_TAC[];
      DISJ2_TAC THEN USE_THEN "ord" (fun th -> ASM_SIMP_TAC[th])]]);;

(* ------------------------------------------------------------------------- *)
(* The functions with rational coefficients: j, j(q^q), the two parameters   *)
(* at the cusps and the modular unit lie in the function field of level N q  *)
(* and are fixed by the coefficient map of every automorphism of k0 over the *)
(* rationals.                                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_COEFFMAP_MEM = prove
 (`!(k0:B ring) (hq:real->B) f0 x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        x IN ring_carrier f0 /\
        x IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (rational_field,k0) hq x IN
            ring_carrier(laurent_base_change (rational_field,k0) hq f0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`; `k0:B ring`; `hq:real->B`;
      `x:((1->num)->real)#((1->num)->real)->bool`] LAURENT_COEFFMAP) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD];
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
    EXISTS_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
    ASM_REWRITE_TAC[]]);;

let X0NQ_RATIONAL_FUNCTIONS_FIXED = prove
 (`!(k0:B ring) (hq:real->B) N q sg.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0) /\ ring_automorphism k0 sg /\
        (!c. c IN ring_carrier rational_field ==> sg(hq c) = hq c)
        ==> (modular_jbar k0 hq IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             laurent_coeffmap (k0,k0) sg (modular_jbar k0 hq) =
             modular_jbar k0 hq) /\
            (modular_jnbar k0 hq q IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             laurent_coeffmap (k0,k0) sg (modular_jnbar k0 hq q) =
             modular_jnbar k0 hq q) /\
            (prolong_tuple_t_infty k0 hq N q IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             laurent_coeffmap (k0,k0) sg (prolong_tuple_t_infty k0 hq N q) =
             prolong_tuple_t_infty k0 hq N q) /\
            (prolong_tuple_t_zero k0 hq N q IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             laurent_coeffmap (k0,k0) sg (prolong_tuple_t_zero k0 hq N q) =
             prolong_tuple_t_zero k0 hq N q) /\
            (laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             laurent_coeffmap (k0,k0) sg
               (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q)) =
             laurent_coeffmap (rational_field,k0) hq (modular_unit_series q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k0,k0) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0) /\ q divides N * q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field q (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series q IN ring_carrier(laurent_field rational_field) /\
    modular_unit_series q IN
    ring_carrier(x0_function_field_full rational_field (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER] THEN
    MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jbar k0 hq IN
    ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    modular_jnbar k0 hq q IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
      MP_TAC(ISPECL
       [`rational_field`; `k0:B ring`; `hq:real->B`;
        `x0_function_field_full rational_field q`;
        `x0_function_field_full rational_field (N * q)`]
       LAURENT_BASE_CHANGE_MONO) THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_MONO] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULAR_JNBAR_IN_BASE_CHANGE];
      MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_MEM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0,k0) sg (modular_jbar (k0:B ring) hq) =
    modular_jbar k0 hq /\
    laurent_coeffmap (k0,k0) sg (modular_jnbar k0 hq q) =
    modular_jnbar k0 hq q /\
    laurent_coeffmap (k0,k0) sg
      (laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)) =
    laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_RATIONAL_FIXED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (laurent_coeffmap (k0,k0) sg) /\
    field(modular_function_field_bar k0 hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
  ASM_SIMP_TAC[RING_DIV; RING_POW] THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_coeffmap (k0:B ring,k0) sg`] FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_coeffmap (k0:B ring,k0) sg`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* A place W of level N q and its image under an element sg of the           *)
(* decomposition group: the image is a place, the two reductions move by a   *)
(* common iterate of the Frobenius map on places, the value of the modular   *)
(* unit is moved by sg (so that it is a unit of v at both places or at       *)
(* none), and the two sides at the cusps are kept.                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_DOM_GALOIS_LEMMA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic sg W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) (IMAGE (laurent_coeffmap (k0,k0) sg) W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_fst k0 hq N q sp W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_snd k0 hq N q sp W) /\
            (?j. place_spec_reduce_fst k0 hq N q sp
                   (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
                 ITER j (frob_on_places_geom_level k q N)
                        (place_spec_reduce_fst k0 hq N q sp W) /\
                 place_spec_reduce_snd k0 hq N q sp
                   (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
                 ITER j (frob_on_places_geom_level k q N)
                        (place_spec_reduce_snd k0 hq N q sp W)) /\
            (ring_inv k0
              (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) (IMAGE (laurent_coeffmap (k0,k0) sg) W)
                 (laurent_coeffmap (rational_field,k0) hq
                    (modular_unit_series q))) IN v <=>
             ring_inv k0
              (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) W
                 (laurent_coeffmap (rational_field,k0) hq
                    (modular_unit_series q))) IN v) /\
            (prolong_tuple_is_infty_side k k0 hq N q v red W
             ==> prolong_tuple_is_infty_side k k0 hq N q v red
                   (IMAGE (laurent_coeffmap (k0,k0) sg) W)) /\
            (prolong_tuple_is_zero_side k k0 hq N q v red W
             ==> prolong_tuple_is_zero_side k k0 hq N q v red
                   (IMAGE (laurent_coeffmap (k0,k0) sg) W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `sg:B->B`]
    X0NQ_RATIONAL_FUNCTIONS_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[place_spec_reduce_fst] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[place_spec_reduce_snd] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL X0NQ_REDUCE_DECOMPOSITION) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `laurent_coeffmap (rational_field,k0:B ring) hq
         (modular_unit_series q)`]
     MODULAR_FUNCTION_FIELD_BAR_COEFFMAP_TRANSPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `sg:B->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `curve_eval (k0:B ring,modular_function_field_bar k0 hq (N * q))
        (laurent_const k0) W
        (laurent_coeffmap (rational_field,k0) hq
           (modular_unit_series q))`) THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_CUSPIDAL] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; `sg:B->B`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jbar (k0:B ring) hq`;
      `prolong_tuple_t_infty (k0:B ring) hq N q`] X0NQ_SIDE_COEFFMAP) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[PROLONG_TUPLE_IS_ZERO_SIDE; PROLONG_TUPLE_IS_CUSPIDAL_SND] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; `sg:B->B`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jnbar (k0:B ring) hq q`;
      `prolong_tuple_t_zero (k0:B ring) hq N q`] X0NQ_SIDE_COEFFMAP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The domains of the two charts are stable under the decomposition group.   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_DOM_GALOIS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic sg W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m)
        ==> (W IN ({W | curve_place
                         (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
                        place_spec_strict_fst k k0 hq N q sp W} UNION
                   x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k))
             ==> IMAGE (laurent_coeffmap (k0,k0) sg) W IN
                 ({W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                       place_spec_strict_fst k k0 hq N q sp W} UNION
                  x0nq_fixed_dom_fst k k0 hq N q v red sp
                    (ss_places q N k))) /\
            (W IN ({W | curve_place
                         (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
                        place_spec_strict_snd k k0 hq N q sp W} UNION
                   x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k))
             ==> IMAGE (laurent_coeffmap (k0,k0) sg) W IN
                 ({W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                       place_spec_strict_snd k k0 hq N q sp W} UNION
                  x0nq_fixed_dom_snd k k0 hq N q v red sp
                    (ss_places q N k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] X0_FROB_ON_PLACES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ff1") (LABEL_TAC "ff2")) THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; x0nq_fixed_dom_fst; x0nq_fixed_dom_snd;
              place_spec_strict_fst; place_spec_strict_snd] THEN
  CONJ_TAC THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W`
    ASSUME_TAC THENL [MP_TAC th THEN SMT_TAC[]; MP_TAC th]) THEN
  MP_TAC(SPEC_ALL X0NQ_DOM_GALOIS_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `j:num`]
    X0_FROB_ON_PLACES_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "it" o CONJUNCT1) THEN
  USE_THEN "it" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k)
      (place_spec_reduce_fst (k0:B ring) hq N q sp W)`))) THEN
  USE_THEN "it" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k)
      (place_spec_reduce_snd (k0:B ring) hq N q sp W)`))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `j:num`;
    `place_spec_reduce_fst (k0:B ring) hq N q sp W:
     (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `place_spec_reduce_snd (k0:B ring) hq N q sp W:
     (((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FROB_ON_PLACES_ITER_EQ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `j:num`;
    `place_spec_reduce_snd (k0:B ring) hq N q sp W:
     (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `place_spec_reduce_fst (k0:B ring) hq N q sp W:
     (((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FROB_ON_PLACES_ITER_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  CONV_TAC TAUT);;
the_interface := mg_x0inst_galois_saved_interface;;
type_invention_error := mg_x0inst_galois_saved_tie;;
