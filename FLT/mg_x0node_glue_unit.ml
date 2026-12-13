(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: THE GLUING AT A NODE   *)
(* BY THE MODULAR UNIT.                                                      *)
(*                                                                           *)
(* Let w be a supersingular place of the residue curve X_0(N) over k, let    *)
(* the prolongation tuple have the order law at fixed places, and let f be a *)
(* node integer at w: a function of level N q that is integral for both      *)
(* prolongations and regular at every place over w.                          *)
(*   X0NQ_NODE_RESIDUES_GLUED  the value of the first residue of f at w and  *)
(*       the value of its second residue at Frobenius w are equal.           *)
(* Proof: let u be the modular unit Delta(z) / Delta(q z) with coefficients  *)
(* in k0 and u' its image under the Atkin-Lehner automorphism, so that       *)
(* u' u is the constant q^12. Both lie in both rings of the tuple and in     *)
(* every place over w, because w is affine: they are node integers at w      *)
(* (X0NQ_MODULAR_UNIT_NODE_INTEGERS). The first residue of u' is 0; its      *)
(* second residue is the first residue of u, which is not 0 and vanishes at  *)
(* Frobenius w, a supersingular place. The constant q^12 lies in v and is    *)
(* not 0. So u' u = q^12 * 1 is a crossing in the node integers, from which  *)
(* the two values are equal (X0NQ_NODE_RESIDUES_GLUED_OF_CROSSING). No ring  *)
(* at a point of level q and no case on q or on the value of j is used.      *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   RATIONAL_HOMOMORPHISM_NUM_POW  a ring homomorphism h of the rationals   *)
(*       maps the power q^n of a natural number to the power of the image    *)
(*       of q;                                                               *)
(*   RATIONAL_MONOMORPHISM_NUM_POW_SUBRING  if h is injective and q is not   *)
(*       0, that image lies in every subring and is not 0.                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_crossing.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_tuple.ml";;
type_invention_error := true;;

let mg_x0node_glue_unit_saved_interface = !the_interface;;
prioritize_num();;

(* The variables of a prolongation tuple.                                    *)
let mg_x0ngu_tuple =
  ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
   "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"];;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism h of the rationals maps the power q^n of a natural    *)
(* number q to the n-th power of the image of q in the target ring.          *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HOMOMORPHISM_NUM_POW = prove
 (`!(r:A ring) (h:real->A) q n.
        ring_homomorphism(rational_field,r) h
        ==> h(&q pow n) = ring_pow r (ring_of_num r q) n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun hom ->
    MP_TAC(SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom)) THEN
    MP_TAC(SPECL [`ring_of_num rational_field q`; `n:num`]
      (MATCH_MP RING_HOMOMORPHISM_POW hom))) THEN
  REWRITE_TAC[RING_OF_NUM; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD;
              RATIONAL_CLOSED] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* If h is injective and q is not 0, the image of q^n lies in every subring  *)
(* of the target ring and is not 0.                                          *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_MONOMORPHISM_NUM_POW_SUBRING = prove
 (`!(r:A ring) (h:real->A) s q n.
        ring_monomorphism(rational_field,r) h /\ s subring_of r /\ ~(q = 0)
        ==> h(&q pow n) IN s /\ ~(h(&q pow n) = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RATIONAL_HOMOMORPHISM_NUM_POW th]) THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_NUM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`rational_field`; `r:A ring`; `h:real->A`; `(&q:real) pow n`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]);;

(* ========================================================================= *)
(* THE MODULAR UNIT IN THE NODE INTEGERS.                                    *)
(* ========================================================================= *)

(* The modular unit u = Delta(z) / Delta(q z) with coefficients in k0 and    *)
(* its image under the Atkin-Lehner automorphism are node integers at every  *)
(* place w of the residue curve that holds j (an affine place, so at every   *)
(* supersingular place): they lie in both rings of the tuple and in every    *)
(* place of level N q whose first reduction is w.                            *)
let X0NQ_MODULAR_UNIT_NODE_INTEGERS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u w.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     ~(q divides N) /\
     u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
     modular_jq k IN w
     ==> u IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
         atkin_lehner_bar k0 hq N q u IN
         prolong_tuple_node_integers k0 hq q N sp w1 w2 w`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "nd ue jw") THEN
  REMOVE_THEN "ue" (LABEL_TAC "ue" o SYM) THEN
  (* The unit and its image in the two rings.                                *)
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  INTRO_TAC "uc unz ac u1 ru1 a1 ra1 u2 ru2 a2 ra2 aeq dc" THEN
  REMOVE_THEN "aeq" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
  (* A place of level N q whose first reduction is w.                        *)
  CONJ_TAC THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  INTRO_TAC "pw rw" THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_PAIR_OVER_AFFINE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* THE GLUING AT A NODE.                                                     *)
(* ========================================================================= *)

(* For a node integer f at a supersingular place w the value of its first    *)
(* residue at w and the value of its second residue at Frobenius w are       *)
(* equal: the image u' of the modular unit u under the Atkin-Lehner          *)
(* automorphism, u itself, the constant 1 and q^12 are a crossing in the     *)
(* node integers at w.                                                       *)
let X0NQ_NODE_RESIDUES_GLUED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w f a a'.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     IMAGE red v = ring_carrier k /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k /\
     f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     a IN ring_carrier k /\ a' IN ring_carrier k /\
     (iota(r1 f) IN w /\
      (iota(r1 f) = laurent_const k a \/
       &0 < curve_ord (x0_function_field k N) w
              (ring_sub (x0_function_field k N) (iota(r1 f))
                 (laurent_const k a)))) /\
     (iota(r2 f) IN IMAGE (FST(arith_frob_c k q N)) w /\
      (iota(r2 f) = laurent_const k a' \/
       &0 < curve_ord (x0_function_field k N)
              (IMAGE (FST(arith_frob_c k q N)) w)
              (ring_sub (x0_function_field k N) (iota(r2 f))
                 (laurent_const k a'))))
     ==> a = a'`,
  let finv = prove
   (`!(l:C ring) a x.
        field l /\ a IN ring_carrier l /\ x IN ring_carrier l /\
        ~(x = ring_0 l)
        ==> ring_mul l (ring_mul l a (ring_inv l x)) x =
            ring_mul l a (ring_1 l)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "ack nd ired rd ol ss fn ain ain2 v1 v2") THEN
  USE_THEN "vl" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsub") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` (LABEL_TAC "qnz") THENL
   [USE_THEN "pq" MP_TAC THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,(k0:B ring)) hq`
  (LABEL_TAC "hmono") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  (* The constant q^12 lies in v and is not 0.                               *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `q:num`; `12:num`]
    RATIONAL_MONOMORPHISM_NUM_POW_SUBRING) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  INTRO_TAC "dv dnz" THEN
  (* The place w is affine.                                                  *)
  USE_THEN "ss" (STRIP_ASSUME_TAC o
    REWRITE_RULE[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE;
                 IS_AFFINE_GEOM_PLACE]) THEN
  (* The modular unit u and its image under the Atkin-Lehner automorphism.   *)
  ABBREV_TAC
   `u = laurent_coeffmap (rational_field,k0:B ring) (hq:real->B)
          (modular_unit_series q)` THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  INTRO_TAC "uc unz ac u1 ru1 a1 ra1 u2 ru2 a2 ra2 aeq dc" THEN
  MP_TAC(SPEC_ALL X0NQ_MODULAR_UNIT_NODE_INTEGERS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  INTRO_TAC "un an" THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_SS_ORD_POS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  DISCH_THEN(LABEL_TAC "x2pos") THEN
  (* The field of level N q, the two rings, the residue field.               *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_TUPLE_RESIDUE_HOMS)) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  INTRO_TAC "fbar fx s1 s2 vs1 vs2 h1 h2" THEN
  USE_THEN "pt" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    let rp = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation]
                         (el 4 ths)) in
    LABEL_TAC "ih" (el 2 ths) THEN LABEL_TAC "cw" (el 1 rp) THEN
    LABEL_TAC "ri" (el 3 rp)) THEN
  SUBGOAL_THEN `field(laurent_field (k0:B ring))` (LABEL_TAC "flf") THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  (* The constant 1 is a node integer at w and is not 0.                     *)
  SUBGOAL_THEN
   `ring_1 (laurent_field (k0:B ring)) IN
    prolong_tuple_node_integers k0 hq q N sp w1 w2
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  (LABEL_TAC "one") THENL
   [REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM;
      ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
        MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
    USE_THEN "s1" (fun th -> REWRITE_TAC[MATCH_MP IN_SUBRING_1 th]) THEN
    USE_THEN "s2" (fun th -> REWRITE_TAC[MATCH_MP IN_SUBRING_1 th]) THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP o CONJUNCT1) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "flf" (LABEL_TAC "onz" o MATCH_MP FIELD_NONTRIVIAL) THEN
  (* The constant q^12 as a function of level N q.                           *)
  SUBGOAL_THEN
   `laurent_const (k0:B ring) ((hq:real->B)(&q pow 12)) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  (LABEL_TAC "cc") THENL
   [USE_THEN "s1" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cw" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  (* The product of the unit and its image is that constant.                 *)
  REMOVE_THEN "aeq" (fun aeq ->
    SUBGOAL_THEN
     `ring_mul (laurent_field k0)
        (atkin_lehner_bar (k0:B ring) (hq:real->B) N q
           (u:((1->num)->B)#((1->num)->B)->bool)) u =
      ring_mul (laurent_field k0) (laurent_const k0 (hq(&q pow 12)))
        (ring_1 (laurent_field k0))`
    (LABEL_TAC "xy") THENL
     [REWRITE_TAC[ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
        MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
      SUBST1_TAC aeq THEN MATCH_MP_TAC finv THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (* The map iota of the residue fields sends 0 to 0 and is injective; so    *)
  (* the second residue of the image of the unit, which is the first residue *)
  (* of the unit, is not 0 in the function field of the residue curve.       *)
  USE_THEN "ih" (LABEL_TAC "iz" o MATCH_MP RING_HOMOMORPHISM_0) THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (x0_function_field_full (kr:C ring) N,x0_function_field (k:A ring) N)
     iota`
  (LABEL_TAC "imono") THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) u IN
    ring_carrier(x0_function_field_full (kr:C ring) N)`
  (LABEL_TAC "r1c") THENL
   [USE_THEN "ri" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "imono" (fun mono -> USE_THEN "r1c" (fun r1c ->
    USE_THEN "ru1" (fun ru1 ->
      LABEL_TAC "x2nz"
       (REWRITE_RULE[ru1]
         (MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ mono r1c)))))) THEN
  (* The crossing u' u = q^12 * 1 in the node integers.                      *)
  mg_x0node_vars
   (mg_x0ngu_tuple @ ["w"; "u"; "f"; "a"; "a'"])
   (fun vs ->
      let c,r = chop_list 19 vs in
      MATCH_MP_TAC(ISPECL
       (c @
        [mk_comb(`atkin_lehner_bar (k0:B ring) (hq:real->B) N q`,hd r);
         hd r; `ring_1 (laurent_field (k0:B ring))`;
         `(hq:real->B) (&q pow 12)`] @ tl r)
       X0NQ_NODE_RESIDUES_GLUED_OF_CROSSING)) THEN
  ASM_REWRITE_TAC[RING_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_unit_saved_interface;;
type_invention_error := mg_x0node_glue_unit_saved_tie;;
