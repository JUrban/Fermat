(* ========================================================================= *)
(* The modular unit Delta(z) / Delta(q z) and its Atkin-Lehner image in the  *)
(* two rings of a prolongation tuple.                                        *)
(*                                                                           *)
(* In the frame of FLT/mg_modular_unit_residue.ml (a prime q, a              *)
(* valuation ring v over q, a prolongation tuple of v to the function field  *)
(* of X_0(N q) over k0) let q not divide N, let u be the modular unit and    *)
(* u' its image under the Atkin-Lehner automorphism. This file proves:       *)
(*  - X0NQ_MODULAR_UNIT_ATKIN_LEHNER_IMAGE: u' is the constant q^12 times    *)
(*    the inverse of u;                                                      *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_PAIR: u and u' lie in both rings of the tuple; *)
(*    the first residue of u is not zero and its second residue is zero; for *)
(*    u' it is the other way round, with second residue the first residue of *)
(*    u;                                                                     *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_PAIR_OVER_AFFINE: u and u' lie in every place  *)
(*    of level N q whose first reduction holds j;                            *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_PAIR_PRODUCT: u u' is the constant q^12, an    *)
(*    element of v that is not a unit of v, and as a constant function the   *)
(*    twelfth power of the constant q.                                       *)
(* These four rest on the existence of an Atkin-Lehner automorphism of the   *)
(* function field of X_0(N q) over the rationals for a prime q not dividing  *)
(* N, the theorem EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of     *)
(* FLT/modcurve_atkinlehnerexists.ml.                                        *)
(*                                                                           *)
(* How the proofs go. The second ring of a prolongation tuple is the first   *)
(* ring carried over by the Atkin-Lehner automorphism                        *)
(* (X0NQ_TUPLE_ATKIN_LEHNER_SND), and that automorphism maps u to q^12 / u   *)
(* (from the statement over the rationals,                                   *)
(* ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES). The unit lies in the   *)
(* first ring with residue not zero (X0F_MODULAR_UNIT_FST_INTEGER), so it is *)
(* a unit there and u' lies in it with residue zero, q^12 being zero in the  *)
(* residue field; the automorphism, an involution, then gives the second     *)
(* ring. At a place where j is regular u has order 0                         *)
(* (MODULAR_UNIT_ORD_REGULAR_J).                                             *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - VALUATION_LIES_OVER_NUM_POW_NONUNIT: a positive power of q is a        *)
(*    nonzero nonunit of a valuation ring over q;                            *)
(*  - MODULAR_FUNCTION_FIELD_BAR_INV_LAURENT: the inverse of the field of    *)
(*    level n is that of the Laurent field.                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

(* The needs lines.                                                          *)
let mg_modular_unit_tuple_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
(* The priorities in front of the last needs line make its files be read     *)
(* under the order of the numeral priorities of its own load.                *)
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_modular_unit_tuple_saved_interface = !the_interface;;
prioritize_num();;

(* The eight arguments of a regular prolongation, from its theorem.          *)
let mg_munit_regpro_args th =
  let _,args = strip_comb(concl th) in
  match args with
    [kl; h; v; fbs; wr] ->
      let k,l = dest_pair kl and fb,s = dest_pair fbs
      and w,r = dest_pair wr in
      [k; l; h; v; fb; s; w; r]
  | _ -> failwith "mg_munit_regpro_args";;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A valuation ring v of a field k0 of characteristic zero that lies over a  *)
(* prime q: a positive power of q is a nonzero element of v that is not a    *)
(* unit of v.                                                                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_NUM_POW_NONUNIT = prove
 (`!(k0:B ring) (hq:real->B) v m q n.
        field k0 /\ ring_monomorphism(rational_field,k0) hq /\
        valuation_lies_over k0 (v,m) q /\ ~(q = 0) /\ ~(n = 0)
        ==> hq(&q pow n) IN v /\ ~(hq(&q pow n) = ring_0 k0) /\
            ~(ring_inv k0 (hq(&q pow n)) IN v)`,
  let ipow = prove
   (`!(r:B ring) s j a n.
        ring_ideal (subring_generated r s) j /\ a IN j /\ ~(n = 0)
        ==> ring_pow r a n IN j`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[NOT_SUC; ring_pow] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (r:B ring) s`; `j:B->bool`; `a:B`;
                   `ring_pow (r:B ring) a n`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[ring_ideal; SUBSET]) in
  let qpow = prove
   (`!(k0:B ring) v m q n.
        valuation_lies_over k0 (v,m) q /\ ~(n = 0) /\
        ~(ring_pow k0 (ring_of_num k0 q) n = ring_0 k0)
        ==> ring_pow k0 (ring_of_num k0 q) n IN v /\
            ~(ring_inv k0 (ring_pow k0 (ring_of_num k0 q) n) IN v)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let c = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
      ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 1 c)) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_UNIT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "DJ")) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
    SUBGOAL_THEN `(m:B->bool) SUBSET v` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_ideal]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `c = ring_pow (k0:B ring) (ring_of_num k0 q) n` THEN
    SUBGOAL_THEN `(c:B) IN m` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC ipow THEN
      EXISTS_TAC `v:B->bool` THEN
      ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN REMOVE_THEN "DJ" MP_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:B`) THEN
    ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv (k0:B ring) c` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "c" THEN SIMP_TAC[RING_POW; RING_OF_NUM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `~((hq:real->B)(&q pow n) = ring_0 k0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                   `&q pow n`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hq:real->B)(&q pow n) = ring_pow k0 (ring_of_num k0 q) n`
  SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun hom ->
      MP_TAC(SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom)) THEN
      MP_TAC(SPECL [`ring_of_num rational_field q`; `n:num`]
        (MATCH_MP RING_HOMOMORPHISM_POW hom))) THEN
    REWRITE_TAC[RING_OF_NUM; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD;
                RATIONAL_CLOSED] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC qpow THEN
  EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the field of level n over k0 is the inverse of the Laurent *)
(* field (MODULAR_FUNCTION_FIELD_BAR_INV of FLT/mg_x0node_width_base.ml      *)
(* asks more).                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_INV_LAURENT = prove
 (`!(k0:B ring) (hq:real->B) n x.
        field k0 /\ x IN ring_carrier(modular_function_field_bar k0 hq n)
        ==> ring_inv(modular_function_field_bar k0 hq n) x =
            ring_inv(laurent_field k0) x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(MESON[RING_INV_SUBFIELD_GENERATED_FIELD]
   `!(l:C ring) s z.
        field l /\ z IN ring_carrier(subfield_generated l s)
        ==> ring_inv (subfield_generated l s) z = ring_inv l z`) THEN
  ASM_SIMP_TAC[LAURENT_FIELD]);;

(* ========================================================================= *)
(* THE ATKIN-LEHNER AUTOMORPHISM, THE SECOND RING AND THE UNIT.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The second ring of a prolongation tuple is the first ring carried over by *)
(* the Atkin-Lehner automorphism: a function x of level N q lies in w2 iff   *)
(* its image lies in w1, and then the second residue of x is the first       *)
(* residue of the image.                                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_ATKIN_LEHNER_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 x.
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> atkin_lehner_bar k0 hq N q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            (x IN w2 <=> atkin_lehner_bar k0 hq N q x IN w1) /\
            (x IN w2 ==> r2 x = r1(atkin_lehner_bar k0 hq N q x))`,
  let xv = `x:((1->num)->B)#((1->num)->B)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ATKIN_LEHNER_BAR_IN_CARRIER) THEN
  FIRST_X_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    MP_TAC(SPEC xv (el 9 ths)) THEN
    MP_TAC(SPEC xv (el 8 ths)) THEN
    MP_TAC(SPEC (mk_comb(`atkin_lehner_bar (k0:B ring) hq N q`,xv))
                (el 7 ths))) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner automorphism maps the modular unit u to q^12 / u: over   *)
(* the rationals this is ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES    *)
(* (an Atkin-Lehner automorphism exists for q prime not dividing N), and the *)
(* automorphism over k0 extends the one over the rationals.                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_MODULAR_UNIT_ATKIN_LEHNER_IMAGE = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> atkin_lehner_bar k0 hq N q
             (laurent_coeffmap (rational_field,k0) hq
                (modular_unit_series q)) =
            ring_mul (modular_function_field_bar k0 hq (N * q))
             (laurent_const k0 (hq(&q pow 12)))
             (ring_inv (modular_function_field_bar k0 hq (N * q))
               (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_UNIT_COEFFMAP_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_unit_series q` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_INV_LAURENT] THEN
  REWRITE_TAC[GSYM MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field rational_field) /\
    modular_unit_series q IN ring_carrier(laurent_field rational_field) /\
    &q pow 12 IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD;
                 MODULAR_UNIT_SERIES_IN_CARRIER; IN_RATIONAL_FIELD;
                 RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`; `laurent_field (k0:B ring)`;
    `laurent_coeffmap (rational_field,k0) (hq:real->B)`]
   RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_const rational_field (&q pow 12)`;
    `ring_inv (laurent_field rational_field) (modular_unit_series q)`]) THEN
  ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; RING_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`; `laurent_field (k0:B ring)`;
    `laurent_coeffmap (rational_field,k0) (hq:real->B)`]
   FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE MODULAR UNIT AND ITS ATKIN-LEHNER IMAGE IN A TUPLE. The unit          *)
(* u = Delta(z) / Delta(q z) over k0 and its image under the Atkin-Lehner    *)
(* automorphism, which is q^12 / u: both lie in both rings of the tuple;     *)
(* the first residue of u is not zero and its second residue is zero; for    *)
(* the image it is the other way round, with second residue the first        *)
(* residue of u. (The image is a constant of the maximal ideal of v times    *)
(* the inverse of a unit of the first ring.)                                 *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_PAIR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N)
            /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            atkin_lehner_bar k0 hq N q u IN
                ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            u IN w1 /\ ~(r1 u = ring_0(x0_function_field_full kr N)) /\
            atkin_lehner_bar k0 hq N q u IN w1 /\
            r1(atkin_lehner_bar k0 hq N q u) = ring_0(x0_function_field_full kr
                N) /\
            u IN w2 /\ r2 u = ring_0(x0_function_field_full kr N) /\
            atkin_lehner_bar k0 hq N q u IN w2 /\ r2(atkin_lehner_bar k0 hq N q
                u) = r1 u /\
            atkin_lehner_bar k0 hq N q u =
            ring_mul (modular_function_field_bar k0 hq (N * q)) (laurent_const
                k0 (hq(&q pow 12)))
                     (ring_inv (modular_function_field_bar k0 hq (N * q)) u) /\
            hq(&q pow 12) IN ring_carrier k0`,
  let uv = `u:((1->num)->B)#((1->num)->B)->bool` in
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt nd ueq") THEN
  REMOVE_THEN "ueq" (ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "mono") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "mono"
   (LABEL_TAC "hom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "vl" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
                 `q:num`; `12`] VALUATION_LIES_OVER_NUM_POW_NONUNIT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `c = (hq:real->B)(&q pow 12)` THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_UNIT_COEFFMAP_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(INST [uv,`f:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0F_MODULAR_UNIT_FST_INTEGER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "pt" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "RP1" (el 4 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field_full (kr:C ring) N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "RP1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING rp) in
    LABEL_TAC "R1C" (el 5 ths) THEN LABEL_TAC "R1M" (el 11 ths)) THEN
  USE_THEN "RP1" (fun rp ->
    MP_TAC(ISPECL (mg_munit_regpro_args rp @ [uv])
      CHART_FIBRE_REGPRO_UNIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths)) THEN
  USE_THEN "RP1" (fun rp ->
    MP_TAC(ISPECL (mg_munit_regpro_args rp) CHART_FIBRE_REGPRO_CONST)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ (SPEC `c:B` (CONJUNCT1 th))
                                   (SPEC `c:B` (CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_ATKIN_LEHNER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REMOVE_THEN "R1C" (MP_TAC o SPEC
   `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
      (u:((1->num)->B)#((1->num)->B)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "R1M" (MP_TAC o SPECL
   [`laurent_const (k0:B ring) c`;
    `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
       (u:((1->num)->B)#((1->num)->B)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN STRIP_TAC THEN
  MP_TAC(INST [uv,`x:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_SND)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; uv]
    ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [mk_comb(`atkin_lehner_bar (k0:B ring) hq N q`,uv),
               `x:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_SND)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE UNIT AND ITS IMAGE OVER AN AFFINE PLACE. At a place W of level N q    *)
(* whose first reduction holds j, the function j is regular at W, so the     *)
(* unit has order 0 there, and its Atkin-Lehner image is a constant times    *)
(* its inverse: both lie in W.                                               *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_PAIR_OVER_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u W.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N)
            /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) W /\
        modular_jq k IN place_spec_reduce_fst k0 hq N q sp W
        ==> u IN W /\ atkin_lehner_bar k0 hq N q u IN W`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt nd ueq pl jsp") THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "mono") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "mono"
   (LABEL_TAC "hom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "vl" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(SPEC_ALL X0NQ_REDUCE_FST_JBAR_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_UNIT_ORD_REGULAR_J) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 6 ths) THEN ASSUME_TAC(el 8 ths)) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_MODULAR_UNIT_PAIR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[el 11 (CONJUNCTS th)]));;

(* ------------------------------------------------------------------------- *)
(* The product of the unit and its Atkin-Lehner image is the constant q^12;  *)
(* the image is not zero; q^12 is an element of v, not zero and not a unit   *)
(* of v, and as a constant function it is the twelfth power of the constant  *)
(* q.                                                                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_modular_unit_tuple_saved_interface;;
type_invention_error := mg_modular_unit_tuple_saved_tie;;
