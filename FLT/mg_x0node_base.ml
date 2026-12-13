(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the node ring at a     *)
(* place w of the residue curve over a subfield Kf of k0, and the            *)
(* coefficient ring v INTER Kf. First facts, with no hypothesis on the       *)
(* model beyond the typing of its parts.                                     *)
(*                                                                           *)
(* The node ring is the ring generated in the field of level N q by the node *)
(* integers over Kf: the functions over Kf that are integral for both        *)
(* prolongations and regular at every place whose first reduction is w. Its  *)
(* elements have these three properties (X0NQ_NODE_RING_SUBSET), a unit has  *)
(* its inverse in it (X0NQ_NODE_RING_UNIT_INV), and the node integers are a  *)
(* subring of the field of level N q, so they are the carrier of the node    *)
(* ring (X0NQ_NODE_INTEGERS_SUBRING); node coordinates over a field are node *)
(* coordinates over every larger field (X0NQ_NODE_COORDINATES_MONO).         *)
(*                                                                           *)
(* The coefficient ring of a number field Kf is a discrete valuation ring;   *)
(* an element vpi whose multiples are the kernel of the reduction generates  *)
(* its maximal ideal (X0NQ_COEFF_RING_UNIFORMIZER). Its constants lie in the *)
(* node ring, the constant map is a ring homomorphism into the node ring,    *)
(* and a constant of the maximal ideal is not a unit there                   *)
(* (X0NQ_NODE_RING_CONST, X0NQ_NODE_RING_CONST_NONUNIT).                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 10 theorems of this file are kept.   *)
let mg_x0node_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
type_invention_error := false;;
needs "FLT/curvekummer.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/nodecoeffdvrchar.ml";;
type_invention_error := true;;

let mg_x0node_base_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* Two tactics. The first proves the antecedent of a goal (p ==> q) ==> r by *)
(* rewriting with the assumptions and a list of theorems and leaves q ==> r. *)
(* The second puts an assumption with a label, specialized to a list of      *)
(* terms, before the goal and proves its antecedent in that way. (Rewriting  *)
(* the whole goal with the assumptions would rewrite the specialized         *)
(* assumption to T by itself.)                                               *)
(* ------------------------------------------------------------------------- *)

let mg_x0node_ants ths =
  ANTS_TAC THENL [ASM_REWRITE_TAC ths THEN NO_TAC; ALL_TAC];;

let mg_x0node_use s tms ths =
  USE_THEN s (MP_TAC o SPECL tms) THEN mg_x0node_ants ths;;

(* The free variables of a goal and its assumptions with given names, handed *)
(* to a tactic (so that a variable with a long type need not be typed in a   *)
(* quotation).                                                               *)

let mg_x0node_vars names (ttac:term list -> tactic) : tactic =
  fun (asl,w) ->
    let fvs = itlist (fun (_,th) a -> union (frees(concl th)) a)
                     asl (frees w) in
    let var s =
      try find (fun v -> fst(dest_var v) = s) fvs
      with Failure _ -> failwith ("mg_x0node_vars: " ^ s) in
    ttac (map var names) (asl,w);;
(* ------------------------------------------------------------------------- *)
(* The node ring at a place w of the residue curve                           *)
(* ------------------------------------------------------------------------- *)

(* The elements of the node ring (the ring generated by the node integers    *)
(* over Kf) are integral for both prolongations and regular at every place   *)
(* whose first reduction is w.                                               *)
let X0NQ_NODE_RING_SUBSET = prove
 (`!(k0:B ring) (hq:real->B) q N
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
     (w2:(((1->num)->B)#((1->num)->B)->bool)->bool) Kf
     (w:((((1->num)->A)#((1->num)->A)->bool)->bool)) f.
     valuation_subring (modular_function_field_bar k0 hq (N * q)) w1 /\
         valuation_subring (modular_function_field_bar k0 hq (N * q)) w2 /\
     f IN ring_carrier(subring_generated (modular_function_field_bar k0 hq (N *
         q)) (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w))
     ==> f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ f IN w1
         /\ f IN w2 /\
         !U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\ place_spec_reduce_fst k0 hq N q sp U = w
             ==> f IN U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!sb. sb subring_of (modular_function_field_bar (k0:B ring) hq (N * q)) /\
         prolong_tuple_node_integers_over k0 hq q N
             (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool)) w1 w2 Kf
           (w:((((1->num)->A)#((1->num)->A)->bool)->bool)) SUBSET sb
         ==> f IN sb`
  (LABEL_TAC "min") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
         `sb:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `prolong_tuple_node_integers_over (k0:B ring) hq q N
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w1 w2 Kf
         (w:((((1->num)->A)#((1->num)->A)->bool)->bool))`]
             SUBRING_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `w1 subring_of (modular_function_field_bar (k0:B ring) hq (N *
      q)) /\ w2 subring_of (modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN w1 /\ f IN w2`
      STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REMOVE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; PROLONG_TUPLE_NODE_INTEGERS_OVER;
                PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `U:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN STRIP_TAC THEN
  REMOVE_THEN "min" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; PROLONG_TUPLE_NODE_INTEGERS_OVER;
              PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* A unit of the node ring has its inverse (in the field of level N q) in    *)
(* the node ring.                                                            *)
let X0NQ_NODE_RING_UNIT_INV = prove
 (`!(k0:B ring) (hq:real->B) q N
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
     (w2:(((1->num)->B)#((1->num)->B)->bool)->bool) Kf
     (w:((((1->num)->A)#((1->num)->A)->bool)->bool)) un.
     ring_unit (subring_generated (modular_function_field_bar k0 hq (N * q))
         (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w)) un
     ==> un IN ring_carrier(subring_generated (modular_function_field_bar k0 hq
         (N * q)) (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w))
         /\
         ring_inv (modular_function_field_bar k0 hq (N * q)) un IN
             ring_carrier(subring_generated (modular_function_field_bar k0 hq
             (N * q)) (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf
             w)) /\
         ring_mul (modular_function_field_bar k0 hq (N * q)) un (ring_inv
             (modular_function_field_bar k0 hq (N * q)) un) = ring_1
             (modular_function_field_bar k0 hq (N * q))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ui:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC))
       THEN
  SUBGOAL_THEN `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) un
      = ui` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The coefficient ring v INTER Kf                                           *)
(* ------------------------------------------------------------------------- *)

(* The coefficient ring of a number field Kf inside k0 is a discrete         *)
(* valuation ring; an element vpi whose multiples are the kernel of the      *)
(* reduction is irreducible in it and generates its maximal ideal mk, whose  *)
(* elements are not units.                                                   *)
let X0NQ_COEFF_RING_UNIFORMIZER = prove
 (`!(k:A ring) (k0:B ring) q v (red:B->A) Kf vpi mk.
     valuation_subring k0 v /\ Kf subfield_of k0 /\
     number_field(subfield_generated k0 Kf) /\ field k /\ prime q /\
     ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k) red /\
     (!c. c IN v ==> (red c = ring_0 k <=> ~ring_unit (subring_generated k0 v)
         c)) /\ vpi IN coeff_subring v Kf /\ (!d. d IN coeff_subring v Kf ==>
         (red d = ring_0 k <=> ?d'. d' IN coeff_subring v Kf /\ d = ring_mul k0
         vpi d')) /\
     maximal_ideal (subring_generated k0 (coeff_subring v Kf)) mk
     ==> coeff_subring v Kf subring_of k0 /\
         ring_carrier(subring_generated k0 (coeff_subring v Kf)) =
             coeff_subring v Kf /\
         DVR(subring_generated k0 (coeff_subring v Kf)) /\ ring_irreducible
             (subring_generated k0 (coeff_subring v Kf)) vpi /\
         (!d. d IN mk
              ==> d IN coeff_subring v Kf /\ ~ring_unit (subring_generated k0
                  (coeff_subring v Kf)) d) /\
         mk = ideal_generated (subring_generated k0 (coeff_subring v Kf))
             {vpi}`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs kf nf fk pq ch hr hker vp unif mk" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff_subring v Kf subring_of (k0:B ring)` (LABEL_TAC "cs")
  THENL
   [REWRITE_TAC[coeff_subring] THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k0:B ring) (coeff_subring v
      Kf)) = coeff_subring v Kf` (LABEL_TAC "car")
  THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `Kf:B->bool`;
                 `red:B->A`; `q:num`] DVR_COEFF_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dvr") THEN
  USE_THEN "dvr" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN
   `mk = {x:B | x IN coeff_subring v Kf /\ ~ring_unit (subring_generated (k0:B
       ring) (coeff_subring v Kf)) x}`
  (LABEL_TAC "mkn") THENL
   [MP_TAC(ISPECL [`subring_generated (k0:B ring) (coeff_subring v Kf)`;
       `mk:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN coeff_subring v Kf
          ==> (ring_unit (subring_generated (k0:B ring) (coeff_subring v Kf)) x
              <=> ~((red:B->A) x = ring_0 k))`
  (LABEL_TAC "un") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN v /\ x IN Kf` STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[coeff_subring; IN_INTER]; ALL_TAC] THEN
    mg_x0node_use "hker" [`x:B`] [] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`; `x:B`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `x:B`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[coeff_subring; IN_INTER] THEN
    MP_TAC(ISPECL [`k0:B ring`; `Kf:B->bool`; `x:B`] IN_SUBFIELD_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B. d IN mk ==> d IN coeff_subring v Kf /\ ~ring_unit (subring_generated
       (k0:B ring) (coeff_subring v Kf)) d`
  (LABEL_TAC "mkd") THENL
   [USE_THEN "mkn" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `mk = ideal_generated (subring_generated (k0:B ring)
      (coeff_subring v Kf)) {vpi:B}` (LABEL_TAC "mkv")
  THENL
   [USE_THEN "mkn" SUBST1_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k0:B ring) (coeff_subring v Kf)`;
        `vpi:B`] IDEAL_GENERATED_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_divides;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN coeff_subring v Kf` THEN ASM_REWRITE_TAC[] THEN
    mg_x0node_use "un" [`x:B`] [] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[] THEN mg_x0node_use "unif" [`x:B`] [] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "mkn" (K ALL_TAC) THEN REMOVE_THEN "mkv" SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated (k0:B ring) (coeff_subring v Kf)`; `vpi:B`]
      MAXIMAL_IDEAL_SING) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_base_saved_interface;;
type_invention_error := mg_x0node_base_saved_tie;;
