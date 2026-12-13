(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the exponent of a      *)
(* crossing at a node against the orders of the residues.                    *)
(*                                                                           *)
(* At a supersingular place w of the residue curve the node ring has node    *)
(* coordinates (x,y): x y = c^e un with c the constant of an element of the  *)
(* valuation ring v whose reduction is 0 and un a unit. The main theorem     *)
(* X0NQ_CROSSING_EXPONENT_MUL_ORDER: if x', y' are node integers with        *)
(* x' y' = c^e' un', un' a unit, the second residue of x' is not 0 and has   *)
(* the order r at the Frobenius image of w, and the first residue of y' is   *)
(* not 0, then r * e = e'. So the exponent of a crossing is determined by    *)
(* any such pair. The proof: if e' < r e the function x^r / x' lies in the   *)
(* first valuation ring with residue 0 (RESIDUE_KERNEL_CROSSING_POW), in the *)
(* second with a residue of order 0 at the Frobenius image                   *)
(* (RESIDUE_KERNEL_QUOTIENT_ORD), and has the order 0 at every place over w  *)
(* (X0NQ_NODE_CROSSING_ORD_ZERO); by the regularity law its two residues     *)
(* have a common value at w and at the Frobenius image, which is 0           *)
(* (X0NQ_REGULARITY_FST_ZERO). If r e < e' the same holds for x' / x^r.      *)
(*                                                                           *)
(* General lemmas, for a subring w of a field with a homomorphism rho whose  *)
(* kernel is the set of the elements that are 0 or have no inverse in w:     *)
(* RESIDUE_KERNEL_UNIT, RESIDUE_KERNEL_QUOTIENT,                             *)
(* RESIDUE_KERNEL_CROSSING_FACTOR, RESIDUE_KERNEL_CROSSING_POW,              *)
(* RESIDUE_KERNEL_QUOTIENT_ORD; RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES.      *)
(* For a prolongation tuple: X0NQ_TUPLE_RESIDUE_KERNELS (the two residue     *)
(* maps iota o r1, iota o r2 have such kernels) and                          *)
(* X0NQ_TUPLE_RESIDUE_CONSTANT (their values at the constants of v).         *)
(*                                                                           *)
(* The second part of the file prepares a pair x', y' of that kind from a    *)
(* crossing in the ring at the point (a,a^q), a = j(w):                      *)
(* X0NQ_SS_PLACE_ORD_JQ_SUB_POW (the function j - (j^q)^q has the order      *)
(* place_ramification_j k N w at w and at the Frobenius image of w, by       *)
(* CURVE_ORD_SUB_POW_POS), NODE_MODULAR_EVAL_BRANCH_FUNCTIONS (the           *)
(* polynomials X1 - X0^q and X0 - X1^q in j and j(q^q)), the lemmas on two   *)
(* generators g, g0 with (c,g) = (c,g0) under a homomorphism that kills c    *)
(* (RESIDUE_ZERO_OF_IDEAL_PAIR, RESIDUE_ORD_OF_IDEAL_PAIR, by                *)
(* CURVE_ORD_EQ_OF_ASSOCIATES), the operations of the function field over k0 *)
(* (MODULAR_FUNCTION_FIELD_BAR_OPERATIONS, MODULAR_FUNCTION_FIELD_BAR_INV)   *)
(* and X0NQ_COEFF_UNIFORMIZER_FACTS (a generator of the kernel of the        *)
(* reduction on a coefficient ring).                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 29 theorems of this file are kept.   *)

let mg_x0node_width_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_base2.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x0curveover.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := true;;

let mg_x0node_width_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A subring w of a field l with a ring homomorphism rho whose kernel is     *)
(* the set of the elements of w that are 0 or have no inverse in w, as the   *)
(* residue map of a valuation ring is.                                       *)
(* An element with nonzero residue is a unit of w.                           *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_KERNEL_UNIT = prove
 (`!(l:A ring) w (fb:B ring) (rho:A->B) z.
     field l /\ w subring_of l /\
     (!x. x IN w
          ==> (rho x = ring_0 fb <=> x = ring_0 l \/ ~(ring_inv l x IN w))) /\
     z IN w /\ ~(rho z = ring_0 fb)
     ==> z IN ring_carrier l /\ ~(z = ring_0 l) /\ ring_inv l z IN w /\
         ring_mul l z (ring_inv l z) = ring_1 l`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl sw ker zw rz" THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier l` (LABEL_TAC "zc") THENL
   [USE_THEN "sw" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "ker" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
  ASM_REWRITE_TAC[]);;

(* A ring homomorphism on the ring generated by a subring s of r, in terms   *)
(* of the operations of r.                                                   *)
let RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES = prove
 (`!(r:A ring) s (r':B ring) (f:A->B).
     s subring_of r /\ ring_homomorphism(subring_generated r s,r') f
     ==> (!x. x IN s ==> f x IN ring_carrier r') /\
         f(ring_1 r) = ring_1 r' /\
         f(ring_0 r) = ring_0 r' /\
         (!x n. x IN s ==> f(ring_pow r x n) = ring_pow r' (f x) n) /\
         (!x y. x IN s /\ y IN s
                ==> f(ring_mul r x y) = ring_mul r' (f x) (f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The two residue maps of a prolongation tuple: their kernels and their     *)
(* values at the constants.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The kernel of iota o r1 on the first valuation ring w1 is the set of the  *)
(* elements that are 0 or have no inverse in w1; the same for iota o r2.     *)
let X0NQ_TUPLE_RESIDUE_KERNELS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
     field k /\ field kr /\ ~(N = 0) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
         (redbar,iota,(w1,r1),(w2,r2))
     ==> (!f. f IN w1
              ==> ((iota o r1) f = ring_0(x0_function_field k N) <=>
                   f = ring_0(modular_function_field_bar k0 hq (N * q)) \/
                       ~(ring_inv (modular_function_field_bar k0 hq (N * q)) f
                       IN w1))) /\
         (!f. f IN w2
              ==> ((iota o r2) f = ring_0(x0_function_field k N) <=>
                   f = ring_0(modular_function_field_bar k0 hq (N * q)) \/
                       ~(ring_inv (modular_function_field_bar k0 hq (N * q)) f
                       IN w2)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONGATION_TUPLE; regular_prolongation] THEN
  INTRO_TAC "fk fkr nz (t1 t2 t3 t4 (v1 c1 h1 i1 ke1 s1 e1) \
             (v2 c2 h2 i2 ke2 s2 e2) t7 t8 t9 t10 t11)" THEN
  SUBGOAL_THEN `ring_monomorphism (x0_function_field_full (kr:C ring)
      N,x0_function_field (k:A ring) N)
      (iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`
  (LABEL_TAC "mono") THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
      MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THEN X_GEN_TAC
      `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC
  THENL
   [SUBGOAL_THEN
       `(r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f IN
       ring_carrier(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
     [USE_THEN "i1" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x0_function_field_full (kr:C ring) N`; `x0_function_field
        (k:A ring) N`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ke1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f IN
        ring_carrier(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
     [USE_THEN "i2" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x0_function_field_full (kr:C ring) N`; `x0_function_field
        (k:A ring) N`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ke2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A constant a of v lies in both valuation rings and both residues of it    *)
(* are the constant of the reduction of a.                                   *)
let X0NQ_TUPLE_RESIDUE_CONSTANT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 a.
     field k /\ field kr /\ ~(N = 0) /\ IMAGE res v = ring_carrier kr /\
     prolongation_tuple k k0 hq q N v red (kr,res)
         (redbar,iota,(w1,r1),(w2,r2)) /\
     a IN v /\ a IN ring_carrier k0
     ==> laurent_const k0 a IN w1 /\ laurent_const k0 a IN w2 /\
         iota(r1(laurent_const k0 a)) = laurent_const k (red a) /\
         iota(r2(laurent_const k0 a)) = laurent_const k (red a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONGATION_TUPLE; regular_prolongation] THEN
  INTRO_TAC "fk fkr nz imr (t1 t2 t3 t4 (v1 c1 h1 i1 ke1 s1 e1) \
             (v2 c2 h2 i2 ke2 s2 e2) t7 t8 t9 t10 t11) av ac" THEN
  SUBGOAL_THEN `(res:B->C) a IN ring_carrier kr` (LABEL_TAC "rc") THENL
   [USE_THEN "imr" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) (laurent_const kr ((res:B->C) a)) =
    laurent_const (k:A ring) ((red:B->A) a)`
  (LABEL_TAC "io") THENL
   [SUBGOAL_THEN
     `laurent_const kr ((res:B->C) a) IN ring_carrier(x0_function_field_full
         (kr:C ring) N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[MC_X0_FULL_GENS; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
   ["t4"; "t7"; "t8"; "t9"; "t10"; "t11"; "ke1"; "ke2"; "e1"; "e2"] THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on the ring generated by a subring, for differences and    *)
(* sums; two elements x, d of a field with x = d b and d = x b' for b, b' in *)
(* a place have the same order there.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_FROM_SUBRING_SUB = prove
 (`!(r:A ring) s (r':B ring) (f:A->B).
     s subring_of r /\ ring_homomorphism(subring_generated r s,r') f
     ==> (!x y. x IN s /\ y IN s
                ==> f(ring_sub r x y) = ring_sub r' (f x) (f y)) /\
         (!x y. x IN s /\ y IN s
                ==> f(ring_add r x y) = ring_add r' (f x) (f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; ring_sub] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two generators g, g0 with (c,g) = (c,g0) in a ring, and a homomorphism    *)
(* rho that kills c. Then rho g = rho g0 * rho y for some y; so rho g is 0   *)
(* if rho g0 is, and at a place that holds the images of rho the two images  *)
(* have the same order. The ideals are taken in the ring generated by a      *)
(* subset p of a ring l0 whose operations are those of the ring l that       *)
(* carries the domain s of rho.                                              *)
(* ------------------------------------------------------------------------- *)

(* The operations of the function field of level n over k0 are those of the  *)
(* Laurent field.                                                            *)
let MODULAR_FUNCTION_FIELD_BAR_OPERATIONS = prove
 (`!(k0:B ring) (hq:real->B) n.
     ring_0 (laurent_field k0) = ring_0 (modular_function_field_bar k0 hq n) /\
     ring_1 (laurent_field k0) = ring_1 (modular_function_field_bar k0 hq n) /\
     ring_add (laurent_field k0) =
     ring_add (modular_function_field_bar k0 hq n) /\
     ring_mul (laurent_field k0) =
     ring_mul (modular_function_field_bar k0 hq n) /\
     ring_sub (laurent_field k0) =
     ring_sub (modular_function_field_bar k0 hq n) /\
     ring_pow (laurent_field k0) =
     ring_pow (modular_function_field_bar k0 hq n)`,
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              RING_SUB_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* An element vpi of the coefficient ring v INTER Kf whose multiples are the *)
(* kernel of the reduction lies in v and reduces to 0; if a power of it      *)
(* times a unit is the prime q, it is not 0.                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COEFF_UNIFORMIZER_FACTS = prove
 (`!(k:A ring) (k0:B ring) v (red:B->A) Kf vpi.
     valuation_subring k0 v /\ Kf subfield_of k0 /\
     vpi IN coeff_subring v Kf /\
     (!d. d IN coeff_subring v Kf
          ==> (red d = ring_0 k <=>
               ?d'. d' IN coeff_subring v Kf /\ d = ring_mul k0 vpi d'))
     ==> coeff_subring v Kf subring_of k0 /\ vpi IN v /\
         vpi IN ring_carrier k0 /\ red vpi = ring_0 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs kf vp unif" THEN
  SUBGOAL_THEN `coeff_subring (v:B->bool) Kf subring_of k0` (LABEL_TAC "cs")
  THENL
   [REWRITE_TAC[coeff_subring] THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN
    USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `(vpi:B) IN ring_carrier k0` (LABEL_TAC "pc") THENL
   [USE_THEN "cs" MP_TAC THEN REWRITE_TAC[subring_of; SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "vp" MP_TAC THEN SIMP_TAC[coeff_subring; IN_INTER]; ALL_TAC] THEN
  USE_THEN "unif" (MP_TAC o SPEC `vpi:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `ring_1 (k0:B ring)` THEN CONJ_TAC THENL
   [USE_THEN "cs" MP_TAC THEN SIMP_TAC[subring_of];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_width_base_saved_interface;;
type_invention_error := mg_x0node_width_base_saved_tie;;
