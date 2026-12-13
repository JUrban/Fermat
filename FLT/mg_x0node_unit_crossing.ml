(* ========================================================================= *)
(* The crossing equation at a node of X_0(N q) over the rationals            *)
(*                                                                           *)
(* Let q be a prime not dividing N, v a valuation ring of k0 over q with a   *)
(* place specialization to k, ((w1,r1),(w2,r2)) a prolongation tuple of      *)
(* level N q that is a model with the order law at the fixed places, and Ws  *)
(* a finite set of supersingular places of level N with the regularity law   *)
(* and the node value law. At every w of Ws there are node coordinates       *)
(* (x,y) over the image of the rationals with                                *)
(*      x y = q^n,     n = place_width_char k q N w,                         *)
(* as functions of level N q: no unit and no larger field of definition      *)
(* (X0NQ_NODE_CROSSING_OVER_RATIONALS). In the shape of a crossing           *)
(* presentation over a number field fixed by inertia in which q generates    *)
(* the kernel of the reduction: that field is the image of the rationals and *)
(* the unit is 1 (X0NQ_NODE_CROSSING_PRESENTATION).                          *)
(*                                                                           *)
(* How the proof goes. NODE_CROSSING_OF_UNIT (FLT/                           *)
(* mg_node_unit_crossing.ml) is applied to the field of level N q with the   *)
(* two valuation rings and their residue maps into the function field of     *)
(* X_0(N) over k, the places w and its Frobenius image, the ring of the      *)
(* functions regular at every place over w, the field generated over the     *)
(* rationals by j(q) and j(q^(N q)), the constant q, and the modular unit u  *)
(* with its image u' = q^12 / u under the Atkin-Lehner automorphism          *)
(* (m = 12). The common value of the residues is the regularity law at w; a  *)
(* function regular over w whose residues have the order 0 at w and at its   *)
(* Frobenius image has no zero over w by the order law at the fixed place w  *)
(* (X0NQ_NODE_INTEGER_SHIFT_REGULAR at the constant 0; the square of         *)
(* Frobenius fixes w); the order nu of the first residue of u at w and at    *)
(* its Frobenius image is (12 DIV ec_jwidth_char) times the ramification     *)
(* index of j at w, so i nu = 12 gives i = place_width_char k q N w          *)
(* (NODE_CROSSING_WIDTH_ARITH). The facts on the modular unit are those of  *)
(* FLT/mg_modular_unit_tuple.ml and FLT/                                     *)
(* mg_modular_unit_residue.ml, the divisibility by q on the second side is   *)
(* X0NQ_TUPLE_FIELD_OVER_SND_DIVISIBLE (FLT/mg_x0node_snd_divisible.ml).     *)
(* Three theorems of other files enter: the exact lift at a node             *)
(* (X0NQ_NODE_EXACT_LIFT_SND of FLT/mg_x0node_exact_lift.ml), node           *)
(* coordinates over the rationals (X0NQ_NODE_COORDINATES_OVER_RATIONALS of   *)
(* FLT/mg_x0node_coords.ml), and the square of Frobenius at a                *)
(* supersingular place (X0NQ_SS_PLACE_FROBENIUS_SQUARE of                    *)
(* FLT/mg_x0node_frobsq.ml).                                                 *)
(*                                                                           *)
(* General lemmas: EC_JWIDTH_CHAR_CASES.                                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_unit_crossing_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_noderesidues.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_coeff.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_node_unit_crossing.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_tuple.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_heightone_gauss.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0node_snd_divisible.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_coords.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mg_x0node_frobsq.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_exact_lift.ml";;
type_invention_error := true;;

let mg_x0node_unit_crossing_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The width of a j-invariant in characteristic q, and the exponent          *)
(* ------------------------------------------------------------------------- *)

(* The width of a j-invariant in characteristic q is 1, 2, 3, 6 or 12.      *)
let EC_JWIDTH_CHAR_CASES = prove
 (`!(k:A ring) q j.
     ec_jwidth_char k q j = 1 \/ ec_jwidth_char k q j = 2 \/
     ec_jwidth_char k q j = 3 \/ ec_jwidth_char k q j = 6 \/
     ec_jwidth_char k q j = 12`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_JWIDTH_CHAR; ec_jwidth] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* If i (12 / jw) e = 12 for a divisor jw of 12, then jw DIV e = i.         *)
let NODE_CROSSING_WIDTH_ARITH = prove
 (`!i jw e.
     (jw = 1 \/ jw = 2 \/ jw = 3 \/ jw = 6 \/ jw = 12) /\
     i * ((12 DIV jw) * e) = 12
     ==> jw DIV e = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MATCH_MP_TAC DIV_OF_MUL_EQ_POS THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* The frame at a node: the context, the constant q, the tube                *)
(* ------------------------------------------------------------------------- *)

(* the antecedents of the crossing statement, labelled *)
let X0NQ_CROSSING_INTRO_TAC =
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq nz vlo fk chk hred ha hb ps fkr hres imr kres \
             pt ack nd kerv model ol fin wss rl nvl ww";;

(* the places, the fields, the two valuation rings and their residue maps *)
let X0NQ_CROSSING_FRAME_TAC =
  SUBGOAL_THEN `w IN ss_places q N (k:A ring)` (LABEL_TAC "wsp") THENL
   [USE_THEN "wss" MATCH_MP_TAC THEN USE_THEN "ww" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "wsp" (MP_TAC o REWRITE_RULE
    [SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE]) THEN
  INTRO_TAC "wpl wdeg waff wj" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hqh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  USE_THEN "vlo" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsr") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  mg_x0node_vars ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res";
                  "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_TUPLE_RESIDUE_HOMS) THEN
              MP_TAC(REWRITE_RULE[o_THM]
                (ISPECL vs X0NQ_TUPLE_RESIDUE_KERNELS))) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "k1 k2" THEN
  INTRO_TAC "fF fFk s1 s2 v1 v2 h1 h2" THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ext") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ext0") THEN
  mg_x0node_vars ["k"; "q"; "N"; "w"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_ARITH_FROB_PLACE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fwpl") THEN
  SUBGOAL_THEN
   `laurent_const (k:A ring) (ring_0 k) = ring_0(x0_function_field k N)`
  (LABEL_TAC "c0k") THENL
   [USE_THEN "ext" MP_TAC THEN REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ALL_TAC];;

(* the prime q in k0 and its constant *)
let X0NQ_CROSSING_CONST_TAC =
  SUBGOAL_THEN
   `ring_of_num (k0:B ring) q IN v /\
    ring_of_num k0 q IN ring_carrier k0 /\
    ~(ring_of_num k0 q = ring_0 k0) /\
    (red:B->A) (ring_of_num k0 q) = ring_0 k`
  (CONJUNCTS_THEN2 (LABEL_TAC "qv") (CONJUNCTS_THEN2 (LABEL_TAC "qc")
    (CONJUNCTS_THEN2 (LABEL_TAC "qnz") (LABEL_TAC "redq")))) THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_NUM];
      REWRITE_TAC[RING_OF_NUM];
      SUBGOAL_THEN `ring_char (k0:B ring) = 0` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
          RING_CHAR_MONOMORPHIC_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_MESON_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS;
                    RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ];
        ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
        ASM_MESON_TAC[PRIME_0]];
      MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `k:A ring`;
                     `red:B->A`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  mg_x0node_vars ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res";
                  "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
   (fun vs -> MP_TAC(ISPECL (vs @ [`ring_of_num (k0:B ring) q`])
      X0NQ_TUPLE_RESIDUE_CONSTANT)) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "c1 c2 r1c r2c";;

let X0NQ_CROSSING_TUBE_TAC =
  ABBREV_TAC
   `tb = {f | f IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                                  (N * q)) /\
              !U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) U /\
                  place_spec_reduce_fst k0 hq N q
                    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                        ((((1->num)->A)#((1->num)->A)->bool)->bool)) U =
                  (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
                  ==> f IN U}` THEN
  POP_ASSUM(LABEL_TAC "tbdef") THEN
  SUBGOAL_THEN
   `(!f. f IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                             (N * q)) /\
         (!U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) U /\
              place_spec_reduce_fst k0 hq N q
                (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                    ((((1->num)->A)#((1->num)->A)->bool)->bool)) U =
              (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
              ==> f IN U)
         ==> f IN tb) /\
    (!f U. f IN tb /\
           curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\
           place_spec_reduce_fst k0 hq N q sp U = w
           ==> f IN U) /\
    (!f. f IN tb
         ==> f IN ring_carrier(modular_function_field_bar k0 hq (N * q)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "tb_in")
    (CONJUNCTS_THEN2 (LABEL_TAC "tb_out") (LABEL_TAC "tb_car"))) THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tb subring_of modular_function_field_bar (k0:B ring) hq (N * q)`
  (LABEL_TAC "sT") THENL
   [SUBGOAL_THEN
     `!U. curve_place (k0,modular_function_field_bar (k0:B ring) hq (N * q))
            (laurent_const k0) U
          ==> U subring_of modular_function_field_bar k0 hq (N * q)`
    MP_TAC THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "tb" THEN REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tbdef" (K ALL_TAC) THEN
  (* the constants are regular over w *)
  SUBGOAL_THEN
   `!a. a IN ring_carrier (k0:B ring) ==> laurent_const k0 a IN tb`
  (LABEL_TAC "ctb") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "tb_in" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "ext0" MP_TAC THEN REWRITE_TAC[field_extension] THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP o CONJUNCT1) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC];;

let X0NQ_CROSSING_FIELD_TAC =
  SUBGOAL_THEN
   `IMAGE (hq:real->B) (ring_carrier rational_field) SUBSET ring_carrier k0`
  (LABEL_TAC "qsub") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `node_field_over (k0:B ring) (N * q)
      (IMAGE (hq:real->B) (ring_carrier rational_field)) subfield_of
    modular_function_field_bar k0 hq (N * q)`
  (LABEL_TAC "sK") THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[node_field_over] THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[LAURENT_FIELD];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`;
                     `IMAGE (hq:real->B) (ring_carrier rational_field)`]
        NODE_FIELD_OVER_SUBSET_BAR) THEN
      ASM_REWRITE_TAC[modular_function_field_bar; laurent_base_change]];
    ALL_TAC] THEN
  (* the constant of q: in the field over the rationals, not 0, and its    *)
  (* inverse is a constant                                                  *)
  USE_THEN "ext0" (STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) (ring_of_num k0 q) IN
    node_field_over k0 (N * q)
      (IMAGE (hq:real->B) (ring_carrier rational_field))`
  (LABEL_TAC "cK") THENL
   [SUBGOAL_THEN
     `laurent_const (k0:B ring) (ring_of_num k0 q) =
      ring_of_num (modular_function_field_bar k0 hq (N * q)) q`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
      SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_NUM THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_const (k0:B ring) (ring_of_num k0 q) =
      ring_0(modular_function_field_bar k0 hq (N * q))) /\
    ring_inv (modular_function_field_bar k0 hq (N * q))
      (laurent_const k0 (ring_of_num k0 q)) IN tb`
  (CONJUNCTS_THEN2 (LABEL_TAC "cnz") (LABEL_TAC "icT")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`;
                     `modular_function_field_bar (k0:B ring) hq (N * q)`;
                     `laurent_const (k0:B ring)`; `ring_of_num (k0:B ring) q`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "qnz" ACCEPT_TAC;
      MP_TAC(ISPECL [`k0:B ring`;
                     `modular_function_field_bar (k0:B ring) hq (N * q)`;
                     `laurent_const (k0:B ring)`] FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_of_num (k0:B ring) q`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "ctb" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The modular unit and its Atkin-Lehner image                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CROSSING_UNIT_TAC =
  let idu = prove
   (`!(l:A ring) u c.
       field l /\ u IN ring_carrier l /\ c IN ring_carrier l /\
       ~(u = ring_0 l)
       ==> ring_mul l u (ring_mul l c (ring_inv l u)) = c`,
    FIELD_TAC) in
  ABBREV_TAC
   `u = laurent_coeffmap (rational_field,(k0:B ring)) hq
          (modular_unit_series q)` THEN
  POP_ASSUM(LABEL_TAC "udef") THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "u"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_TUPLE_MODULAR_UNIT_PAIR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "uF unz upF u1 r1u up1 r1up u2 r2u0 up2 r2up upeq q12c" THEN
  (* u u' = (the constant of q)^12 *)
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) u
      (atkin_lehner_bar k0 hq N q u) =
    ring_pow (modular_function_field_bar k0 hq (N * q))
      (laurent_const k0 (ring_of_num k0 q)) 12`
  (LABEL_TAC "uu") THENL
   [REMOVE_THEN "upeq" SUBST1_TAC THEN
    SUBGOAL_THEN
     `laurent_const (k0:B ring) (hq(&q pow 12)) =
      ring_pow (modular_function_field_bar k0 hq (N * q))
        (laurent_const k0 (ring_of_num k0 q)) 12`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(hq:real->B)(&q pow 12) = ring_pow k0 (ring_of_num k0 q) 12`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
          RING_HOMOMORPHISM_POW) THEN
        MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
          RING_HOMOMORPHISM_RING_OF_NUM) THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        DISCH_THEN(MP_TAC o SPECL [`&q:real`; `12`]) THEN
        REWRITE_TAC[RATIONAL_NUM];
        MP_TAC(ISPECL
         [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
          `laurent_const (k0:B ring)`] RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_of_num (k0:B ring) q`; `12`]) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC idu THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POW THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  REMOVE_THEN "upeq" (K ALL_TAC) THEN
  (* u' is regular over w *)
  SUBGOAL_THEN `atkin_lehner_bar (k0:B ring) hq N q u IN tb`
  (LABEL_TAC "uT") THENL
   [USE_THEN "tb_in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    mg_x0node_vars
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr";
      "res"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "u"; "U"]
     (fun vs -> MP_TAC(SPECL vs X0NQ_TUPLE_MODULAR_UNIT_PAIR_OVER_AFFINE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "waff" MP_TAC THEN
      SIMP_TAC[IS_AFFINE_GEOM_PLACE];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the orders of the first residue of u at w and at its Frobenius image *)
  ABBREV_TAC
   `nu = (12 DIV ec_jwidth_char (k:A ring) q
             (curve_eval (k,x0_function_field k N) (laurent_const k) w
                (modular_jq k))) *
         place_ramification_j k N w` THEN
  POP_ASSUM(LABEL_TAC "nudef") THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "u"; "w"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_TUPLE_MODULAR_UNIT_SS_ORD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "o1u o2u" THEN
  (* the residues of u and u' in the residue field over k *)
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "ioh" (el 2 cs) THEN
    MP_TAC(el 4 (CONJUNCTS(REWRITE_RULE[regular_prolongation] (el 4 cs)))))
  THEN
  DISCH_THEN(MP_TAC o SPEC `u:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "iu1") THEN
  SUBGOAL_THEN
   `~((iota:(((1->num)->C)#((1->num)->C)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))
        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool)) u) =
      ring_0(x0_function_field (k:A ring) N)) /\
    iota (r1 (atkin_lehner_bar (k0:B ring) hq N q u)) =
    ring_0(x0_function_field k N) /\
    iota ((r2:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->C)#((1->num)->C)->bool))
            (atkin_lehner_bar k0 hq N q u)) = iota (r1 u)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rho1u")
    (CONJUNCTS_THEN2 (LABEL_TAC "rho1up") (LABEL_TAC "rho2up"))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "k1" (MP_TAC o SPEC `u:((1->num)->B)#((1->num)->B)->bool`)
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ioh" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the general theorem at the node                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CROSSING_FROBSQ_TAC =
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (FST(arith_frob_c (k:A ring) q N))
      (IMAGE (FST(arith_frob_c k q N))
         (w:(((1->num)->A)#((1->num)->A)->bool)->bool)) = w`
  (LABEL_TAC "fr2") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `IMAGE (FST(arith_frob_c (k:A ring) q N))
         (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
      ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    mg_x0node_vars
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "w"]
     (fun vs -> MP_TAC(SPECL vs X0NQ_SS_PLACE_FROBENIUS_SQUARE)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "hred" (fun th -> LABEL_TAC "red0"
    (REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
      (MATCH_MP RING_HOMOMORPHISM_0 th))) THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) (ring_0 k0) =
    ring_0(modular_function_field_bar k0 hq (N * q))`
  (LABEL_TAC "c00") THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  USE_THEN "h1" (fun th -> USE_THEN "s1" (fun s -> LABEL_TAC "rc1"
    (REWRITE_RULE[o_THM] (CONJUNCT1
      (MATCH_MP RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES (CONJ s th)))))) THEN
  USE_THEN "h2" (fun th -> USE_THEN "s2" (fun s -> LABEL_TAC "rc2"
    (REWRITE_RULE[o_THM] (CONJUNCT1
      (MATCH_MP RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES (CONJ s th)))))) THEN
  USE_THEN "ctb" (fun th -> USE_THEN "qc" (fun q ->
    LABEL_TAC "cT" (MATCH_MP th q)));;

(* the common value of the two residues: the regularity law at w *)
let X0NQ_CROSSING_VALUE_TAC =
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  USE_THEN "rl" (fun th -> mg_x0node_vars ["f"; "w"] (fun vs ->
    MP_TAC(SPECL vs (CONJUNCT2
      (REWRITE_RULE[PROLONG_TUPLE_REGULARITY_LAW] th))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`;
      `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `f:((1->num)->B)#((1->num)->B)->bool`] CURVE_PLACE_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tb_out" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

(* the divisibility, the lift and the start of the general theorem *)
let X0NQ_CROSSING_DIV_TAC =
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "f"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_TUPLE_FIELD_OVER_SND_DIVISIBLE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];;

let X0NQ_CROSSING_LIFT_TAC =
  X_GEN_TAC `b:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "Ws"; "w"; "b"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_NODE_EXACT_LIFT_SND)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS_OVER; PROLONG_TUPLE_NODE_INTEGERS;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "tb_in" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[subring_of; SUBSET];;

let X0NQ_CROSSING_START_TAC =
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_NODE_COORDINATES_OVER_RATIONALS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_COORDINATES;
              PROLONG_TUPLE_NODE_INTEGERS_OVER; PROLONG_TUPLE_NODE_INTEGERS;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `y0:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `y0:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "tb_in" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[subring_of; SUBSET];;

(* A function of both valuation rings, regular over w, whose residues have  *)
(* the order 0 at w and at its Frobenius image, has no zero over w: the     *)
(* shift by the constant 0 and the order law at the fixed place w.          *)
let X0NQ_CROSSING_UNITS_TAC =
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL
   [USE_THEN "tb_car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tb_in" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN U` ASSUME_TAC THENL
   [USE_THEN "tb_out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"; "f"]
   (fun vs -> MP_TAC(ISPECL (vs @ [`ring_0 (k0:B ring)`])
      X0NQ_NODE_INTEGER_SHIFT_REGULAR)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "tb_out" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_SUBRING_0];
      mg_x0node_vars ["iota"; "r1"; "f"] (fun vs ->
        MP_TAC(ISPEC (mk_comb(el 0 vs,mk_comb(el 1 vs,el 2 vs)))
          (ISPEC `x0_function_field (k:A ring) N` RING_SUB_RZERO))) THEN
      ANTS_TAC THENL
       [USE_THEN "rc1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_LT_REFL];
      mg_x0node_vars ["iota"; "r2"; "f"] (fun vs ->
        MP_TAC(ISPEC (mk_comb(el 0 vs,mk_comb(el 1 vs,el 2 vs)))
          (ISPEC `x0_function_field (k:A ring) N` RING_SUB_RZERO))) THEN
      ANTS_TAC THENL
       [USE_THEN "rc2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_LT_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  REWRITE_TAC[DE_MORGAN_THM; INT_NOT_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
       (f:((1->num)->B)#((1->num)->B)->bool)`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `f:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC;;

(* the general theorem at the node w *)
let X0NQ_CROSSING_APPLY_TAC =
  mg_x0node_vars ["w1"; "w2"; "iota"; "r1"; "r2"; "w"; "tb"; "u"; "nu"]
   (fun vs ->
      let w1 = el 0 vs and w2 = el 1 vs and io = el 2 vs and r1 = el 3 vs
      and r2 = el 4 vs and w = el 5 vs and tb = el 6 vs and u = el 7 vs
      and nu = el 8 vs in
      MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq (N * q)`; w1; w2;
        `x0_function_field (k:A ring) N`;
        mk_icomb(mk_icomb(`(o):(Y->Z)->(X->Y)->X->Z`,io),r1);
        mk_icomb(mk_icomb(`(o):(Y->Z)->(X->Y)->X->Z`,io),r2);
        `k:A ring`; `laurent_const (k:A ring)`; w;
        mk_icomb(`IMAGE (FST(arith_frob_c (k:A ring) q N))`,w); tb;
        `node_field_over (k0:B ring) (N * q)
           (IMAGE (hq:real->B) (ring_carrier rational_field))`;
        `laurent_const (k0:B ring) (ring_of_num k0 q)`; u;
        mk_icomb(`atkin_lehner_bar (k0:B ring) hq N q`,u); `12`; nu]
       NODE_CROSSING_OF_UNIT)) THEN
  REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X0NQ_CROSSING_VALUE_TAC; X0NQ_CROSSING_UNITS_TAC;
      X0NQ_CROSSING_DIV_TAC; X0NQ_CROSSING_LIFT_TAC;
      X0NQ_CROSSING_START_TAC];
    ALL_TAC];;

(* the pair found, as node coordinates, and the exponent as the width *)
let X0NQ_CROSSING_FINISH_TAC =
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nupos")
   (X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
       (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`x:((1->num)->B)#((1->num)->B)->bool`;
    `y:((1->num)->B)#((1->num)->B)->bool`] THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_COORDINATES;
              PROLONG_TUPLE_NODE_INTEGERS_OVER; PROLONG_TUPLE_NODE_INTEGERS;
              IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "tb_out" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "tb_out" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN REWRITE_TAC[PLACE_WIDTH_CHAR] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NODE_CROSSING_WIDTH_ARITH THEN
    ASM_REWRITE_TAC[EC_JWIDTH_CHAR_CASES]];;

(* ------------------------------------------------------------------------- *)
(* The crossing equation over the rationals                                  *)
(* ------------------------------------------------------------------------- *)

(* At every place w of Ws there are node coordinates (x,y) over the image   *)
(* of the rationals with x y = q^(place_width_char k q N w).               *)
let X0NQ_NODE_CROSSING_OVER_RATIONALS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 Ws w.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\ ~(q divides N) /\
   (!c. c IN v ==> (red c = ring_0 k <=> ~ring_unit (subring_generated k0
       v) c)) /\ prolong_tuple_is_model k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\ prolong_tuple_order_law_fixed k k0
       hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) /\
   FINITE Ws /\ (!w. w IN Ws ==> w IN ss_places q N k) /\
       prolong_tuple_regularity_law k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) Ws /\ prolong_tuple_node_value_law k
       k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) Ws /\ w IN Ws
   ==> ?x y. prolong_tuple_node_coordinates k k0 hq q N sp kr
               (redbar,iota,(w1,r1),(w2,r2))
               (IMAGE hq (ring_carrier rational_field)) w (x,y) /\
             ring_mul (modular_function_field_bar k0 hq (N * q)) x y =
             ring_pow (modular_function_field_bar k0 hq (N * q))
               (laurent_const k0 (ring_of_num k0 q))
               (place_width_char k q N w)`,
  X0NQ_CROSSING_INTRO_TAC THEN X0NQ_CROSSING_FRAME_TAC THEN
  X0NQ_CROSSING_CONST_TAC THEN X0NQ_CROSSING_TUBE_TAC THEN
  X0NQ_CROSSING_FIELD_TAC THEN X0NQ_CROSSING_UNIT_TAC THEN
  X0NQ_CROSSING_FROBSQ_TAC THEN X0NQ_CROSSING_APPLY_TAC THEN
  X0NQ_CROSSING_FINISH_TAC);;

(* The same as a crossing presentation over a number field fixed by        *)
(* inertia in which q generates the kernel of the reduction: the image of   *)
(* the rationals, with the unit 1.                                          *)
let X0NQ_NODE_CROSSING_PRESENTATION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 Ws w.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\ ~(q divides N) /\
   (!c. c IN v ==> (red c = ring_0 k <=> ~ring_unit (subring_generated k0
       v) c)) /\ prolong_tuple_is_model k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\ prolong_tuple_order_law_fixed k k0
       hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) /\
   FINITE Ws /\ (!w. w IN Ws ==> w IN ss_places q N k) /\
       prolong_tuple_regularity_law k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) Ws /\ prolong_tuple_node_value_law k
       k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) Ws /\ w IN Ws
   ==> ?Kf. Kf subfield_of k0 /\ number_field(subfield_generated k0 Kf) /\
            (!s z. s IN group_carrier(inertia_group(rational_field,k0) hq
                (subring_generated k0 v) m) /\ z IN Kf ==> s z = z) /\
            (!d. d IN coeff_subring v Kf
                 ==> (red d = ring_0 k <=>
                      ?d'. d' IN coeff_subring v Kf /\
                           d = ring_mul k0 (ring_of_num k0 q) d')) /\
            ?x y un.
              prolong_tuple_node_coordinates k k0 hq q N sp kr
                  (redbar,iota,(w1,r1),(w2,r2)) Kf w (x,y) /\
              ring_unit (subring_generated (modular_function_field_bar k0
                  hq (N * q)) (prolong_tuple_node_integers_over k0 hq q N
                  sp w1 w2 Kf w)) un /\ ring_mul
                  (modular_function_field_bar k0 hq (N * q)) x y = ring_mul
                  (modular_function_field_bar k0 hq (N * q)) (ring_pow
                  (modular_function_field_bar k0 hq (N * q)) (laurent_const
                  k0 (ring_of_num k0 q)) (place_width_char k q N w)) un`,
  let ifix = prove
   (`!(k:A ring) (l:B ring) (h:A->B) b Q s x.
       s IN group_carrier(inertia_group(k,l) h b Q) /\ x IN ring_carrier k
       ==> s(h x) = h x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[inertia_group] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_MESON_TAC[])
  and unit1 = prove
   (`!(r:A ring) s. ring_unit (subring_generated r s) (ring_1 r)`,
    MESON_TAC[RING_UNIT_1; SUBRING_GENERATED]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP X0NQ_NODE_CROSSING_OVER_RATIONALS) THEN
  POP_ASSUM MP_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq nz vlo fk chk hred ha hb ps fkr hres imr kres \
             pt ack nd kerv model ol fin wss rl nvl ww" THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "nc") (LABEL_TAC "xy")))) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hqh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    RATIONAL_FIELD_IMAGE_SUBFIELD_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "qsub qnf" THEN
  SUBGOAL_THEN
   `!s z. s IN group_carrier(inertia_group(rational_field,k0) (hq:real->B)
            (subring_generated k0 v) m) /\
          z IN IMAGE hq (ring_carrier rational_field)
          ==> s z = z`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `s:B->B` THEN X_GEN_TAC `z:B` THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`rational_field`; `k0:B ring`; `hq:real->B`;
      `subring_generated (k0:B ring) v`; `m:B->bool`; `s:B->B`; `a:real`]
     ifix) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
    `red:B->A`; `q:num`; `IMAGE (hq:real->B) (ring_carrier rational_field)`]
   COEFF_SUBRING_RED_KERNEL_INERTIA_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kerq")] THEN
  EXISTS_TAC `IMAGE (hq:real->B) (ring_carrier rational_field)` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`x:((1->num)->B)#((1->num)->B)->bool`;
    `y:((1->num)->B)#((1->num)->B)->bool`;
    `ring_1 (modular_function_field_bar (k0:B ring) hq (N * q))`] THEN
  ASM_REWRITE_TAC[unit1] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_POW THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
            RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_unit_crossing_saved_interface;;
type_invention_error := mg_x0node_unit_crossing_saved_tie;;
