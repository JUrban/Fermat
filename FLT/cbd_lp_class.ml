(* ========================================================================= *)
(* cbd_lp_class.ml -- Langlands-Tunnell: the spherical Hecke algebra at a    *)
(* good prime acts on a class space through one character.                   *)
(*                                                                           *)
(* k a number field, v a nonzero prime, G = GL2 of the completion of k at    *)
(* v, K = local_integral_set k v its integral subgroup, H =                  *)
(* cbd_local_spherical k v the Hecke algebra of (G,K) with complex values,   *)
(* e = the embedding of G into GL2 of the adeles of k. For a class space     *)
(* with the table ((nt,ea,eb),chi,cht), level lev and bad set s not          *)
(* containing v:                                                             *)
(*                                                                           *)
(*  LP_SPHERICAL_CHARACTER. For complex av, bv there is one                  *)
(*    functional sig, chosen                                                 *)
(*    from (k,v,av,bv) alone: if bv is not 0 it is a character of H with     *)
(*    sig(cbd_hecke_power_sum k v n) = satake_pow complex_ring n av bv and   *)
(*    sig(the indicator of the scalar pr^n) = (bv / N(v))^n for every        *)
(*    irreducible element pr; and for every class space with ea v = av,      *)
(*    eb v = bv, every member w (0 allowed) and two pure test functions      *)
(*    with unit factorizations that differ only at v, by a spherical         *)
(*    component fs v and its convolution with a spherical y:                 *)
(*    conv_op k f' w = sig y * conv_op k f w.                                *)
(*  LP_POWER_SUM_SPHERICAL_CLASS, LP_POWER_SUM_CLASS, LP_SCALAR_CLASS: the   *)
(*    cases y = a power sum (with a                                          *)
(*    spherical component, and with the unit and a function variable that    *)
(*    satisfies the recursion of the power sums for an irreducible element)  *)
(*    and y = the indicator of a scalar.                                     *)
(*                                                                           *)
(* How. (1) Local: a function on G that is left invariant under K and an     *)
(* eigenfunction of the indicators of the double cosets of diag(p,1) and of  *)
(* the scalar p is an eigenfunction of every Hecke function, with the        *)
(* character that has these two values (GL2_HECKE_EIGENFUNCTION_CHARACTER):  *)
(* the Hecke functions that kill it are an ideal of the ring of Hecke        *)
(* functions (hecke_function_ring), and the quotient map and the character   *)
(* followed by the structure map agree on                                    *)
(* the two generators, hence everywhere by the uniqueness part of            *)
(* GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ (FLT/localgl2.ml). The        *)
(* character itself is the existence part; its values at the power sums      *)
(* come from the recursion (ANN_POWER_SUM_CLAUSES), at the scalars from      *)
(* HECKE_INDICATOR_CENTRAL_MUL. (2) A member w of the class space: its       *)
(* slices z |-> w(g * e(z^-1)) are left invariant under K and are            *)
(* eigenfunctions of the two generators with the eigenvalues ea v and        *)
(* eb v / N(v): the clauses of isotypic_cusp_form_at, with the Hecke         *)
(* generator of v written as e(diag(pg,1)) (HECKE_GENERATOR_UNIFORMIZER) and *)
(* a local coset system from GPS_COSET_SYSTEM and STA_COSET_SYSTEM_LOCAL.    *)
(* So every y in H acts on w by sig y; if eb v = 0 then w = 0. (3) Transfer: *)
(* with a function f0 that has the unit at v (STF_TENSOR_UNIT_FACTORIZATION) *)
(* the bridge over the left cosets (STA_HECKE_BRIDGE_LEFT) gives             *)
(* conv_op k f w = (fs v).(conv_op k f0 w) and conv_op k f' w =              *)
(* (fs v * y).(conv_op k f0 w) = y.(conv_op k f w), because the action is    *)
(* multiplicative on functions that are right invariant under e(K)           *)
(* (HECKE_ACTION_COMPOSE) and conv_op k f0 w is right invariant; and         *)
(* conv_op k f w is again a member (STF_STABLE).                             *)
(*                                                                           *)
(* Other files that are needed: FLT/cbd_stf_action.ml and                    *)
(* FLT/cbd_stf_testfn.ml (bridges, unit factorizations),                     *)
(* FLT/cbd_gps_domain.ml (GPS_COSET_SYSTEM),                                 *)
(* FLT/localgl2iwahori.ml (the module theorems),                             *)
(* FLT/cbd_inert_hecke.ml (hecke_function_ring),                             *)
(* FLT/cbd_reg_eigen.ml (the action lemmas HECKE_ACTION_.., the residue      *)
(* ring of the place), FLT/cbd_ann_finite.ml (the power sums).               *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 25 theorems of this file are kept.  *)

let cbd_lp_class_saved_tie = !type_invention_error;;
(* The definitions (FLT/cbd_defs.ml through FLT/cbd_ann_defs.ml),            *)
(* the vocabulary of FLT/cbd_gps_defs.ml, the module theorems of the         *)
(* Hecke algebra of a pair.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
(* The files on the trace formula: bridges and unit factorizations           *)
(* (cbd_stf_action.ml), test functions (cbd_stf_testfn.ml), GPS_COSET_SYSTEM *)
(* and GPSD_EMBED_HOMOMORPHISM (cbd_gps_domain.ml).                          *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* The Hecke functions as a ring.                                            *)
type_invention_error := false;;
needs "FLT/cbd_inert_hecke.ml";;
(* The action of a Hecke algebra on the functions on a larger group          *)
(* (HECKE_ACTION_..), the residue ring of the place.                         *)
type_invention_error := false;;
needs "FLT/cbd_reg_eigen.ml";;
(* The power sums.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := true;;

let cbd_lp_class_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The conjunct of a theorem whose head constant has the given name.         *)

let cbdlp1_conjunct (s:string) (th:thm) =
  find (fun c -> try fst(dest_const(fst(strip_comb(concl c)))) = s
                 with Failure _ -> false) (CONJUNCTS th);;

(* Types of the adeles of k:A ring and of the completions at a prime         *)
(* (parsing only; removed at the end of the file).                           *)

new_type_abbrev("lp1_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("lp1_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* The terms r, k, h, p of the place v of the number field k, for            *)
(* instantiating the theorems on a discrete valuation ring.                  *)

let cbdlp1_place_terms =
 [`(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)):(num->A->bool)ring`;
  `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))):(lp1_lf)ring`;
  `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)) a}):(num->A->bool)->lp1_lf`;
  `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) wq):num->A->bool`];;


(* ========================================================================= *)
(* The convolution with the zero function is zero. A function on GL2 of the  *)
(* fraction field of a discrete valuation ring with finite residue ring that *)
(* is left invariant under the integral group and is an eigenfunction of the *)
(* two generators of the spherical Hecke algebra (the indicators of the      *)
(* double cosets of diag(p,1) and of the scalar p) is an eigenfunction of    *)
(* every Hecke function, with the character that has these two values.       *)
(* Proof: the Hecke functions that kill the function form an ideal of the    *)
(* ring of Hecke functions; the quotient map and the character composed with *)
(* the structure map agree on the two generators, hence everywhere, by the   *)
(* uniqueness part of GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ.           *)
(* ========================================================================= *)

let HECKE_CONVOLUTION_COMPLEX_LZERO = prove
 (`!(G:A group) u (f2:A->complex) x.
        hecke_convolution G u complex_ring (\z. Cx(&0)) f2 x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_convolution] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES]
               (ISPEC `complex_ring` RING_SUM_0)]);;

let HECKE_CONVOLUTION_COMPLEX_RZERO = prove
 (`!(G:A group) u (f1:A->complex) x.
        hecke_convolution G u complex_ring f1 (\z. Cx(&0)) x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_convolution] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES]
               (ISPEC `complex_ring` RING_SUM_0)]);;

(* The two cosets of a subset by a central element are equal.               *)

let LEFT_COSET_EQ_RIGHT_COSET_CENTRAL = prove
 (`!(G:A group) u z.
        u SUBSET group_carrier G /\
        (!x. x IN group_carrier G ==> group_mul G z x = group_mul G x z)
        ==> left_coset G z u = right_coset G u z`,
  REWRITE_TAC[left_coset; right_coset; group_setmul; EXTENSION;
              IN_ELIM_THM; IN_SING; SUBSET] THEN
  MESON_TAC[]);;

let GL2_HECKE_EIGENFUNCTION_CHARACTER = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A)
    (chi:(B^2^2->complex)->complex) (ef:B^2^2->complex).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE (ring_carrier(quotient_ring (r:A ring) (ideal_generated r
            {(p:A)}))) /\
        (!f f2. f IN (hecke_functions (general_linear_group (k:B
            ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
            complex_ring) /\ f2 IN (hecke_functions (general_linear_group (k:B
            ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
            complex_ring)
               ==> chi(\z. f z + f2 z) = chi f + chi f2 /\
                   chi(hecke_convolution (general_linear_group (k:B
                       ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                       (group_carrier(general_linear_group (r:A
                       ring):(A^2^2)group))) complex_ring f f2) = chi f * chi
                       f2) /\
        (!c f. f IN (hecke_functions (general_linear_group (k:B
            ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
            complex_ring) ==> chi(\z. c * f z) = c * chi f) /\
        chi(hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
            (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
            complex_ring (group_id (general_linear_group (k:B
            ring):(B^2^2)group))) = Cx(&1) /\
        (!y x. y IN (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) /\ x
            IN group_carrier (general_linear_group (k:B ring):(B^2^2)group)
               ==> ef(group_mul (general_linear_group (k:B ring):(B^2^2)group)
                   y x) = ef x) /\
        (!x. x IN group_carrier (general_linear_group (k:B ring):(B^2^2)group)
             ==> hecke_convolution (general_linear_group (k:B
                 ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                 (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
                 complex_ring (hecke_indicator (general_linear_group (k:B
                 ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                 (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
                 complex_ring (ring_mat2 ((h:A->B) (p:A)) (ring_0 (k:B ring))
                 (ring_0 k) (ring_1 k))) ef x = chi(hecke_indicator
                 (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                 (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
                 (r:A ring):(A^2^2)group))) complex_ring (ring_mat2 ((h:A->B)
                 (p:A)) (ring_0 (k:B ring)) (ring_0 k) (ring_1 k))) * ef x) /\
        (!x. x IN group_carrier (general_linear_group (k:B ring):(B^2^2)group)
             ==> hecke_convolution (general_linear_group (k:B
                 ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                 (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
                 complex_ring (hecke_indicator (general_linear_group (k:B
                 ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                 (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
                 complex_ring (ring_mat2 ((h:A->B) (p:A)) (ring_0 (k:B ring))
                 (ring_0 k) (h p))) ef x = chi(hecke_indicator
                 (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                 (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
                 (r:A ring):(A^2^2)group))) complex_ring (ring_mat2 ((h:A->B)
                 (p:A)) (ring_0 (k:B ring)) (ring_0 k) (h p))) * ef x)
        ==> !f x. f IN (hecke_functions (general_linear_group (k:B
            ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
            complex_ring) /\ x IN group_carrier (general_linear_group (k:B
            ring):(B^2^2)group)
                  ==> hecke_convolution (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier(general_linear_group (r:A
                      ring):(A^2^2)group))) complex_ring f ef x = chi f * ef
                      x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "eT") (LABEL_TAC "eR")))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `complex_ring`]
    GL2_LOCAL_HECKE_MUL_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comm") THEN
  MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
      ring):(A^2^2)group)))`; `complex_ring`]
    CBDH_HECKE_FUNCTION_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "comm" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `hecke_indicator (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
       ring):(A^2^2)group))) complex_ring (group_id (general_linear_group (k:B
       ring):(B^2^2)group)) IN (hecke_functions (general_linear_group (k:B
       ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
       complex_ring) /\
    hecke_indicator (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group))) complex_ring (ring_mat2 ((h:A->B) (p:A)) (ring_0
        (k:B ring)) (ring_0 k) (ring_1 k)) IN (hecke_functions
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group))) complex_ring) /\ hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group))) complex_ring (ring_mat2 ((h:A->B) (p:A)) (ring_0
        (k:B ring)) (ring_0 k) (h p)) IN (hecke_functions (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
        complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CBDH_GL2_HECKE_INDICATOR THEN
    EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC `GG:(B^2^2)group = general_linear_group (k:B ring)` THEN
  ABBREV_TAC `UU = (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))` THEN
  ABBREV_TAC `ihk = hecke_indicator (GG:(B^2^2)group) UU complex_ring
                      (group_id GG)` THEN
  ABBREV_TAC `tt = hecke_indicator (GG:(B^2^2)group) UU complex_ring
                     (ring_mat2 ((h:A->B) (p:A)) (ring_0 (k:B ring)) (ring_0 k)
                         (ring_1 k))` THEN
  ABBREV_TAC `rr = hecke_indicator (GG:(B^2^2)group) UU complex_ring
                     (ring_mat2 ((h:A->B) (p:A)) (ring_0 (k:B ring)) (ring_0 k)
                         (h p))` THEN
  SUBGOAL_THEN `!c. (\z:B^2^2. c * (ihk:B^2^2->complex) z) IN (hecke_functions
      (GG:(B^2^2)group) UU complex_ring)`
  (LABEL_TAC "jin") THENL
   [GEN_TAC THEN MATCH_MP_TAC HECKE_FUNCTIONS_CMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (f:B^2^2->complex). f IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring)
          ==> hecke_convolution (GG:(B^2^2)group) UU complex_ring (\z:B^2^2. c
              * (ihk:B^2^2->complex) z) f = (\z. c * f z)`
  (LABEL_TAC "jmul") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `c:complex`;
        `ihk:B^2^2->complex`; `f:B^2^2->complex`]
      HECKE_CONVOLUTION_LMUL_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`;
        `f:B^2^2->complex`]
      HECKE_CONVOLUTION_LID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `ann = {f:B^2^2->complex | f IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring) /\
                      !x. x IN group_carrier GG
                          ==> hecke_convolution (GG:(B^2^2)group) UU
                              complex_ring f (ef:B^2^2->complex) x = Cx(&0)}`
                              THEN
  SUBGOAL_THEN `!f:B^2^2->complex. f IN ann ==> f IN (hecke_functions
      (GG:(B^2^2)group) UU complex_ring)`
  (LABEL_TAC "i0") THENL
   [EXPAND_TAC "ann" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:B^2^2. Cx(&0)) IN (ann:(B^2^2->complex)->bool)` (LABEL_TAC
      "i1") THENL
   [EXPAND_TAC "ann" THEN
    REWRITE_TAC[IN_ELIM_THM; HECKE_CONVOLUTION_COMPLEX_LZERO] THEN
    MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`]
        CBDH_HECKE_FUNCTIONS_0) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f f2:B^2^2->complex. f IN ann /\ f2 IN ann ==> (\x. f x + f2 x) IN ann`
  (LABEL_TAC "i2") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ann" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`;
         `f:B^2^2->complex`; `f2:B^2^2->complex`]
        HECKE_FUNCTIONS_ADD) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
      MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `f:B^2^2->complex`;
          `f2:B^2^2->complex`; `ef:B^2^2->complex`]
        HECKE_CONVOLUTION_LADD_COMPLEX) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f f2:B^2^2->complex. f IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring) /\ f2 IN ann ==> hecke_convolution (GG:(B^2^2)group) UU
       complex_ring f f2 IN ann`
  (LABEL_TAC "i3") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ann" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`;
          `f:B^2^2->complex`; `f2:B^2^2->complex`;
                     `ef:B^2^2->complex`] HECKE_CONVOLUTION_ASSOC_GEN) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS `hecke_convolution (GG:(B^2^2)group) UU complex_ring
          (f:B^2^2->complex) (\z:B^2^2. Cx(&0)) x` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_CONVOLUTION_EQ_RIGHT THEN ASM_SIMP_TAC[];
        REWRITE_TAC[HECKE_CONVOLUTION_COMPLEX_RZERO]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (hecke_function_ring (GG:(B^2^2)group) UU
      complex_ring) (ann:(B^2^2->complex)->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL; SUBSET] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B^2^2->complex. a IN (hecke_functions (GG:(B^2^2)group) UU complex_ring)
       ==> ring_coset (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
       (ann:(B^2^2->complex)->bool) a IN ring_carrier (quotient_ring
       (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
       (ann:(B^2^2->complex)->bool))`
  (LABEL_TAC "cos") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(hecke_function_ring (GG:(B^2^2)group) UU complex_ring)`;
        `(ann:(B^2^2->complex)->bool)`] QUOTIENT_RING_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:B^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:B^2^2->complex. a IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring) /\ b IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring)
          ==> ring_add (quotient_ring (hecke_function_ring (GG:(B^2^2)group) UU
              complex_ring) (ann:(B^2^2->complex)->bool)) (ring_coset
              (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
              (ann:(B^2^2->complex)->bool) a) (ring_coset (hecke_function_ring
              (GG:(B^2^2)group) UU complex_ring) (ann:(B^2^2->complex)->bool)
              b) =
              ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
                  complex_ring) (ann:(B^2^2->complex)->bool) (\z. a z + b z)`
  (LABEL_TAC "qadd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(hecke_function_ring (GG:(B^2^2)group) UU complex_ring)`;
        `(ann:(B^2^2->complex)->bool)`; `a:B^2^2->complex`; `b:B^2^2->complex`]
      QUOTIENT_RING_ADD) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:B^2^2->complex. a IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring) /\ b IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring)
          ==> ring_mul (quotient_ring (hecke_function_ring (GG:(B^2^2)group) UU
              complex_ring) (ann:(B^2^2->complex)->bool)) (ring_coset
              (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
              (ann:(B^2^2->complex)->bool) a) (ring_coset (hecke_function_ring
              (GG:(B^2^2)group) UU complex_ring) (ann:(B^2^2->complex)->bool)
              b) =
              ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
                  complex_ring) (ann:(B^2^2->complex)->bool) (hecke_convolution
                  (GG:(B^2^2)group) UU complex_ring a b)`
  (LABEL_TAC "qmul") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(hecke_function_ring (GG:(B^2^2)group) UU complex_ring)`;
        `(ann:(B^2^2->complex)->bool)`; `a:B^2^2->complex`; `b:B^2^2->complex`]
      QUOTIENT_RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 (quotient_ring (hecke_function_ring (GG:(B^2^2)group) UU
      complex_ring) (ann:(B^2^2->complex)->bool)) = ring_coset
      (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
      (ann:(B^2^2->complex)->bool) (ihk:B^2^2->complex)` (LABEL_TAC "q1") THENL
   [MP_TAC(ISPECL [`(hecke_function_ring (GG:(B^2^2)group) UU complex_ring)`;
       `(ann:(B^2^2->complex)->bool)`] QUOTIENT_RING_1) THEN
    ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (complex_ring,(quotient_ring (hecke_function_ring
       (GG:(B^2^2)group) UU complex_ring) (ann:(B^2^2->complex)->bool)))
      (\c:complex. ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
          complex_ring) (ann:(B^2^2->complex)->bool) (\z:B^2^2. c *
          (ihk:B^2^2->complex) z))`
  (LABEL_TAC "ihom") THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID; ETA_AX; COMPLEX_ADD_RDISTRIB;
                 GSYM COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:B^2^2->complex) c. f IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring)
          ==> (\z. f z + --(c * (ihk:B^2^2->complex) z)) IN (hecke_functions
              (GG:(B^2^2)group) UU complex_ring)`
  (LABEL_TAC "subin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`; `f:B^2^2->complex`;
      `\z:B^2^2. --(c * (ihk:B^2^2->complex) z)`] HECKE_FUNCTIONS_ADD)) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`; `\z:B^2^2. c *
         (ihk:B^2^2->complex) z`]
     CBDH_HECKE_FUNCTIONS_NEG)) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:B^2^2->complex) c x. f IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring) /\ x IN group_carrier GG
          ==> hecke_convolution (GG:(B^2^2)group) UU complex_ring (\z. f z +
              --(c * (ihk:B^2^2->complex) z)) (ef:B^2^2->complex) x =
              hecke_convolution (GG:(B^2^2)group) UU complex_ring f ef x - c *
                  ef x`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `g2 = \z:B^2^2. --c * (ihk:B^2^2->complex) z` THEN
    SUBGOAL_THEN `(g2:B^2^2->complex) IN (hecke_functions (GG:(B^2^2)group) UU
        complex_ring)` ASSUME_TAC THENL
     [EXPAND_TAC "g2" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z:B^2^2. (f:B^2^2->complex) z + --(c * (ihk:B^2^2->complex) z)) = (\z.
         f z + g2 z)`
    SUBST1_TAC THENL
     [EXPAND_TAC "g2" THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LNEG];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `f:B^2^2->complex`;
        `g2:B^2^2->complex`; `ef:B^2^2->complex`]
      HECKE_CONVOLUTION_LADD_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `hecke_convolution (GG:(B^2^2)group) UU complex_ring
        (g2:B^2^2->complex) (ef:B^2^2->complex) x = --c * ef x`
    SUBST1_TAC THENL
     [EXPAND_TAC "g2" THEN
      MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `--c:complex`;
          `ihk:B^2^2->complex`; `ef:B^2^2->complex`]
        HECKE_CONVOLUTION_LMUL_COMPLEX) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`GG:(B^2^2)group`; `UU:B^2^2->bool`; `complex_ring`;
          `ef:B^2^2->complex`; `x:B^2^2`]
        HECKE_CONVOLUTION_LID_GEN) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:B^2^2->complex) c. a IN (hecke_functions (GG:(B^2^2)group) UU
       complex_ring)
          ==> (ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
              complex_ring) (ann:(B^2^2->complex)->bool) a = ring_coset
              (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
              (ann:(B^2^2->complex)->bool) (\z. c * (ihk:B^2^2->complex) z) <=>
               !x. x IN group_carrier GG
                   ==> hecke_convolution (GG:(B^2^2)group) UU complex_ring a
                       (ef:B^2^2->complex) x = c * ef x)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(hecke_function_ring (GG:(B^2^2)group) UU complex_ring)`;
        `(ann:(B^2^2->complex)->bool)`; `a:B^2^2->complex`;
                   `\z:B^2^2. c * (ihk:B^2^2->complex) z`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_sub] THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    EXPAND_TAC "ann" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `complex_ring`; `(quotient_ring
       (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
       (ann:(B^2^2->complex)->bool))`;
    `\c:complex. ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
        complex_ring) (ann:(B^2^2->complex)->bool) (\z:B^2^2. c *
        (ihk:B^2^2->complex) z)`;
    `ring_0 (quotient_ring (hecke_function_ring (GG:(B^2^2)group) UU
        complex_ring) (ann:(B^2^2->complex)->bool))`; `ring_1 (quotient_ring
        (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
        (ann:(B^2^2->complex)->bool))`]
   GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ) THEN
  ASM_REWRITE_TAC[RING_0; RING_UNIT_1] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_coset (hecke_function_ring (GG:(B^2^2)group) UU complex_ring)
       (ann:(B^2^2->complex)->bool)`;
    `\f:B^2^2->complex. ring_coset (hecke_function_ring (GG:(B^2^2)group) UU
        complex_ring) (ann:(B^2^2->complex)->bool)
                  (\z:B^2^2. (chi:(B^2^2->complex)->complex) f *
                      (ihk:B^2^2->complex) z)`] o
   CONJUNCT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_MUL_LID; ETA_AX;
                 COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC];
    DISCH_THEN(LABEL_TAC "uq")] THEN
  MAP_EVERY X_GEN_TAC [`f:B^2^2->complex`; `x:B^2^2`] THEN STRIP_TAC THEN
  USE_THEN "key" (MP_TAC o SPECL
   [`f:B^2^2->complex`; `(chi:(B^2^2->complex)->complex) f`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "uq" (MP_TAC o SPEC `f:B^2^2->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* The place v of the number field k: the completed ring is a discrete       *)
(* valuation ring with finite residue ring of ideal_norm (ring_of_integers   *)
(* k) v elements (CBDREG3_PLACE_DATUM, CBDREG3_RESIDUE_CARD). The character  *)
(* of the spherical Hecke algebra with the values av at the indicator of     *)
(* diag(pu,1) and bv / N(v) at the indicator of the scalar pu (pu the        *)
(* irreducible element chosen in the definitions), its values at the power   *)
(* sums and at the indicators of the scalars pr^n for every irreducible      *)
(* element pr.                                                               *)
(* ========================================================================= *)

(* The facts of the place as assumptions (the goal has number_field k,       *)
(* prime_ideal (ring_of_integers k) v and ~(v = {ring_0 k}) among its        *)
(* assumptions): DVR, field of fractions, the irreducible element, the Haar  *)
(* measure, the finite residue ring and its cardinality.                     *)

let CBDLP1_PLACE_TAC =
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDREG3_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDREG3_RESIDUE_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let CBDLP1_NORM_NONZERO = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) ==> ~(Cx(&(ideal_norm (ring_of_integers (k:A
            ring)) (v:A->bool))) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    IDEAL_NORM_POS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    POP_ASSUM MP_TAC THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    ARITH_TAC]);;

(* The indicators of the identity, of diag(pu,1) and of the scalar pu are    *)
(* spherical.                                                                *)

let CBDLP1_GENERATORS_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k})
        ==> hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group)) IN (cbd_local_spherical (k:A
            ring) (v:A->bool)) /\
            hecke_indicator (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                (k:A ring) (v:A->bool)) complex_ring (ring_mat2
                ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
                (ring_of_integers (k:A ring)) (v:A->bool)) a}) (@wq.
                ring_irreducible (adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)) wq)) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)))) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)))) (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool))))) IN (cbd_local_spherical (k:A ring)
                (v:A->bool)) /\ hecke_indicator (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                (k:A ring) (v:A->bool)) complex_ring (ring_mat2
                ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
                (ring_of_integers (k:A ring)) (v:A->bool)) a}) (@wq.
                ring_irreducible (adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)) wq)) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)))) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool)))) ((ring_fractionate (adic_completion_ring
                (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
                (adic_completion_ring (ring_of_integers (k:A ring))
                (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers (k:A ring)) (v:A->bool)) wq))) IN
                (cbd_local_spherical (k:A ring) (v:A->bool))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL cbdlp1_place_terms CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC STA_LOCAL_INDICATOR_SPHERICAL THEN
  ASM_REWRITE_TAC[GROUP_ID]);;

let CBDLP1_CHARACTER_EXISTS = prove
 (`!(k:A ring) (v:A->bool) (av:complex) (bv:complex).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) /\ ~(bv = Cx(&0))
        ==> ?sig:((lp1_lf)^2^2->complex)->complex.
              (!y1 y2. y1 IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ y2
                  IN (cbd_local_spherical (k:A ring) (v:A->bool))
                       ==> sig(\z. y1 z + y2 z) = sig y1 + sig y2 /\
                           sig(hecke_convolution (general_linear_group
                               (fraction_ring(adic_completion_ring
                               (ring_of_integers (k:A ring))
                               (v:A->bool))):((lp1_lf)^2^2)group)
                               (local_integral_set (k:A ring) (v:A->bool))
                               complex_ring y1 y2) = sig y1 * sig y2) /\
              (!c y. y IN (cbd_local_spherical (k:A ring) (v:A->bool)) ==>
                  sig(\z. c * y z) = c * sig y) /\
              sig(hecke_indicator (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                  (k:A ring) (v:A->bool)) complex_ring (group_id
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring))
                  (v:A->bool))):((lp1_lf)^2^2)group))) = Cx(&1) /\
              sig(hecke_indicator (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                  (k:A ring) (v:A->bool)) complex_ring (ring_mat2
                  ((ring_fractionate (adic_completion_ring (ring_of_integers
                  (k:A ring)) (v:A->bool)) {a | ring_regular
                  (adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
                  (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))))) = av /\
              sig(hecke_indicator (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                  (k:A ring) (v:A->bool)) complex_ring (ring_mat2
                  ((ring_fractionate (adic_completion_ring (ring_of_integers
                  (k:A ring)) (v:A->bool)) {a | ring_regular
                  (adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
                  (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) ((ring_fractionate
                  (adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool)) {a | ring_regular (adic_completion_ring
                  (ring_of_integers (k:A ring)) (v:A->bool)) a}) (@wq.
                  ring_irreducible (adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)) wq)))) = inv(Cx(&(ideal_norm
                  (ring_of_integers (k:A ring)) (v:A->bool)))) * bv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_NORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (cbdlp1_place_terms @
     [`complex_ring`; `complex_ring`; `\c:complex. c`; `av:complex`;
      `inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))) * bv`])
    GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sig:((lp1_lf)^2^2->complex)->complex`
      STRIP_ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `sig:((lp1_lf)^2^2->complex)->complex` THEN
  REWRITE_TAC[cbd_local_spherical; LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* The values at the power sums of the definitions (ANN_POWER_SUM_CLAUSES:   *)
(* the recursion of the power sums for the chosen irreducible element;       *)
(* satake_pow has the same recursion).                                       *)

let CBDLP1_CHARACTER_POWER_SUM = prove
 (`!(k:A ring) (v:A->bool) (av:complex) (bv:complex)
     (sig:((lp1_lf)^2^2->complex)->complex).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) /\
        (!y1 y2. y1 IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ y2 IN
            (cbd_local_spherical (k:A ring) (v:A->bool))
                 ==> sig(\z. y1 z + y2 z) = sig y1 + sig y2 /\
                     sig(hecke_convolution (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                         (local_integral_set (k:A ring) (v:A->bool))
                         complex_ring y1 y2) = sig y1 * sig y2) /\
        (!c y. y IN (cbd_local_spherical (k:A ring) (v:A->bool)) ==> sig(\z. c
            * y z) = c * sig y) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group))) = Cx(&1) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))))) = av /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)))) =
            inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))) *
            bv
        ==> !n. sig(cbd_hecke_power_sum (k:A ring) (v:A->bool) n) = satake_pow
            complex_ring n av bv`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "lin") (CONJUNCTS_THEN2 (LABEL_TAC "one")
   (CONJUNCTS_THEN2 (LABEL_TAC "sT") (LABEL_TAC "sR")))))))) THEN
  CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_NORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_GENERATORS_SPHERICAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. cbd_hecke_power_sum (k:A ring) (v:A->bool) n IN
      (cbd_local_spherical (k:A ring) (v:A->bool))` (LABEL_TAC "sph") THENL
   [GEN_TAC THEN MATCH_MP_TAC ANN_POWER_SUM_SPHERICAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:(lp1_lf)^2^2->complex) b. a IN (cbd_local_spherical (k:A ring)
       (v:A->bool)) /\ b IN (cbd_local_spherical (k:A ring) (v:A->bool))
          ==> hecke_convolution (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
              (v:A->bool)) complex_ring a b IN (cbd_local_spherical (k:A ring)
              (v:A->bool))`
  (LABEL_TAC "conv") THENL
   [REWRITE_TAC[cbd_local_spherical] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (a:(lp1_lf)^2^2->complex) b. a IN (cbd_local_spherical (k:A ring)
       (v:A->bool)) /\ b IN (cbd_local_spherical (k:A ring) (v:A->bool))
          ==> (sig:((lp1_lf)^2^2->complex)->complex) (\x. a x - c * b x) = sig
              a - c * sig b`
  (LABEL_TAC "siglin") THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `b2 = \x:(lp1_lf)^2^2. --c * (b:(lp1_lf)^2^2->complex) x` THEN
    SUBGOAL_THEN `(b2:(lp1_lf)^2^2->complex) IN (cbd_local_spherical (k:A ring)
        (v:A->bool))` ASSUME_TAC THENL
     [EXPAND_TAC "b2" THEN REWRITE_TAC[cbd_local_spherical] THEN
      MATCH_MP_TAC HECKE_FUNCTIONS_CMUL THEN
      ASM_REWRITE_TAC[GSYM cbd_local_spherical];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:(lp1_lf)^2^2. (a:(lp1_lf)^2^2->complex) x - c *
         (b:(lp1_lf)^2^2->complex) x) = (\x. a x + b2 x)`
    SUBST1_TAC THENL
     [EXPAND_TAC "b2" THEN REWRITE_TAC[FUN_EQ_THM] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "hom" (MP_TAC o SPECL [`a:(lp1_lf)^2^2->complex`;
        `b2:(lp1_lf)^2^2->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    EXPAND_TAC "b2" THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] ANN_POWER_SUM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (sig:((lp1_lf)^2^2->complex)->complex) (cbd_hecke_power_sum (k:A ring)
       (v:A->bool) n) = satake_pow complex_ring n av bv /\
        sig(cbd_hecke_power_sum (k:A ring) (v:A->bool) (n + 1)) = satake_pow
            complex_ring (n + 1) av bv`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[satake_pow; COMPLEX_RING_OF_NUM] THEN
    USE_THEN "lin" (MP_TAC o SPECL [`Cx(&2)`; `hecke_indicator
        (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
        (local_integral_set (k:A ring) (v:A->bool)) complex_ring (group_id
        (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`])
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID];
    POP_ASSUM STRIP_ASSUME_TAC THEN
    REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2:num`] THEN
    ASM_REWRITE_TAC[satake_pow; COMPLEX_RING_SUB; COMPLEX_RING_CLAUSES] THEN
    USE_THEN "siglin" (MP_TAC o SPECL
     [`Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))`;
      `hecke_convolution (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
          (v:A->bool)) complex_ring (hecke_indicator (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
          (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))))) (cbd_hecke_power_sum (k:A ring) (v:A->bool) (n +
          1))`;
      `hecke_convolution (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
          (v:A->bool)) complex_ring (hecke_indicator (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
          (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) wq))))
          (cbd_hecke_power_sum (k:A ring) (v:A->bool) n)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))`
        COMPLEX_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* The values at the indicators of the scalars pr^n, pr any irreducible      *)
(* element (two irreducible elements differ by a unit, so the double cosets  *)
(* of their scalars are equal: CBDANN2_INDICATOR_ASSOCIATE; the indicator    *)
(* of the product with a central element is the convolution:                 *)
(* HECKE_INDICATOR_CENTRAL_MUL).                                             *)

let CBDLP1_CHARACTER_SCALAR = prove
 (`!(k:A ring) (v:A->bool) (bv:complex) (sig:((lp1_lf)^2^2->complex)->complex)
     pr n.
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) /\
        (!y1 y2. y1 IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ y2 IN
            (cbd_local_spherical (k:A ring) (v:A->bool))
                 ==> sig(\z. y1 z + y2 z) = sig y1 + sig y2 /\
                     sig(hecke_convolution (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                         (local_integral_set (k:A ring) (v:A->bool))
                         complex_ring y1 y2) = sig y1 * sig y2) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group))) = Cx(&1) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)))) =
            inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))) *
            bv /\
        ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) pr
        ==> sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 (ring_pow
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))) ((ring_fractionate (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
            a}) (pr:num->A->bool)) n) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_pow
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))) ((ring_fractionate (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
            a}) (pr:num->A->bool)) n))) = (inv(Cx(&(ideal_norm
            (ring_of_integers (k:A ring)) (v:A->bool)))) * bv) pow n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "sR")
   ASSUME_TAC)))))) THEN
  CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
       `pr:num->A->bool`] CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
       `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool)) wq)`; `pr:num->A->bool`; `(local_integral_set (k:A
       ring) (v:A->bool))`;
    `complex_ring`] CBDANN2_INDICATOR_ASSOCIATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; complex_pow; GSYM RING_MATRIX_1_MAT2] THEN
    REWRITE_TAC[GSYM STA_GL_ID] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; complex_pow] THEN
  SUBGOAL_THEN
   `ring_pow (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n IN
       ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool))) /\
    ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))) (ring_pow (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))) ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) a}) (pr:num->A->bool)) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_UNIT_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) a}) (pr:num->A->bool)) n) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_pow
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n)) IN
      group_carrier (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool))) ((ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
       (pr:num->A->bool)) (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pr:num->A->bool)) n))
              (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                  (k:A ring)) (v:A->bool)))) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))))
              (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                  (k:A ring)) (v:A->bool))) ((ring_fractionate
                  (adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool)) {a | ring_regular (adic_completion_ring
                  (ring_of_integers (k:A ring)) (v:A->bool)) a})
                  (pr:num->A->bool)) (ring_pow
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))) ((ring_fractionate (adic_completion_ring
                  (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
                  (adic_completion_ring (ring_of_integers (k:A ring))
                  (v:A->bool)) a}) (pr:num->A->bool)) n)) =
    group_mul (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
        (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers
        (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool))
        (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) a}) (pr:num->A->bool))) (ring_mat2 (ring_pow
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))) ((ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
        (pr:num->A->bool)) n) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_0
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)))) (ring_pow (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))) ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) a}) (pr:num->A->bool)) n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[STA_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MUL; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
       `(local_integral_set (k:A ring) (v:A->bool))`; `complex_ring`;
       `(ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool))
       (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pr:num->A->bool)))`; `(ring_mat2 (ring_pow
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n)
       (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_pow
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n))`]
   HECKE_INDICATOR_CENTRAL_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
       (local_integral_set (k:A ring) (v:A->bool)) complex_ring (ring_mat2
       ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pr:num->A->bool))) IN (cbd_local_spherical (k:A ring)
       (v:A->bool)) /\ hecke_indicator (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
       (v:A->bool)) complex_ring (ring_mat2 (ring_pow
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n)
       (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_pow
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))) ((ring_fractionate (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n)) IN
       (cbd_local_spherical (k:A ring) (v:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC STA_LOCAL_INDICATOR_SPHERICAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o SPECL
   [`hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
       (local_integral_set (k:A ring) (v:A->bool)) complex_ring (ring_mat2
       ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pr:num->A->bool)))`; `hecke_indicator
       (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
       (local_integral_set (k:A ring) (v:A->bool)) complex_ring (ring_mat2
       (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool))) ((ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
       (pr:num->A->bool)) n) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))) (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pr:num->A->bool)) n))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* A member of a class space at a prime v outside the bad set of the level:  *)
(* the clauses of isotypic_cusp_form_at, the Hecke generator of v in local   *)
(* terms, and the slices z |-> w(gx * e(z^-1)) of the member as              *)
(* eigenfunctions of the two generators of the spherical Hecke algebra (e =  *)
(* the embedding of GL2 of the completion at v into GL2 of the adeles).      *)
(* ========================================================================= *)

(* The conjunct of a theorem in which the constants of the first list occur  *)
(* and those of the second list do not.                                      *)

let cbdlp1_pick (yes:string list) (no:string list) (th:thm) =
  let has c tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm in
  find (fun c -> let tm = concl c in
                 forall (fun n -> has n tm) yes &&
                 forall (fun n -> not(has n tm)) no)
       (CONJUNCTS th);;

let CBDLP1_GA_MUL = prove
 (`!k:A ring.
        (group_mul (general_linear_group(adele_ring k)):
           (lp1_ad)^2^2->(lp1_ad)^2^2->(lp1_ad)^2^2) =
        ring_matrix_mul (adele_ring k)`,
  REWRITE_TAC[STA_GL_MUL]);;

let CBDLP1_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc lev s chis nt ea eb chi cht (w:(lp1_ad)^2^2->complex)
     (v:A->bool).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers
            (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k}) /\ ~(v IN s) /\
        w IN cbd_class_space k s0 xc lev s chis ((nt,ea,eb),chi,cht)
        ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)),euclidean) w /\
            (!gx. ~(gx IN (group_carrier (general_linear_group(adele_ring (k:A
                ring)):((lp1_ad)^2^2)group))) ==> w gx = Cx(&0)) /\
            (!x y. x IN (group_carrier (general_linear_group(adele_ring (k:A
                ring)):((lp1_ad)^2^2)group)) /\ y IN lev ==> w(ring_matrix_mul
                (adele_ring (k:A ring)) (x) (y)) = w x) /\
            (!x c. x IN (group_carrier (general_linear_group(adele_ring (k:A
                ring)):((lp1_ad)^2^2)group)) /\ c IN (local_integral_set (k:A
                ring) (v:A->bool))
                   ==> w(ring_matrix_mul (adele_ring (k:A ring)) (x)
                       (finite_gl_embedding (k:A ring) (local_gl_embedding
                       (ring_of_integers k) (v:A->bool) (c)))) = w x) /\
            (?reps. hecke_coset_system (general_linear_group(adele_ring (k:A
                ring)):((lp1_ad)^2^2)group) lev (hecke_generator k v)
                      (0..(ideal_norm (ring_of_integers (k:A ring))
                          (v:A->bool))) reps /\
                    !gx. gx IN (group_carrier (general_linear_group(adele_ring
                        (k:A ring)):((lp1_ad)^2^2)group))
                         ==> vsum (0..(ideal_norm (ring_of_integers (k:A ring))
                             (v:A->bool))) (\i. w(ring_matrix_mul (adele_ring
                             (k:A ring)) (gx) (reps i))) =
                             ea v * w gx) /\
            (!gx. gx IN (group_carrier (general_linear_group(adele_ring (k:A
                ring)):((lp1_ad)^2^2)group))
                  ==> w(ring_matrix_mul (adele_ring (k:A ring))
                      ((ring_matrix_scalar (adele_ring (k:A ring))
                      (ring_matrix_det (adele_ring k) (hecke_generator k
                      (v:A->bool))))) (gx)) =
                      inv(Cx(&(ideal_norm (ring_of_integers (k:A ring))
                          (v:A->bool)))) * eb v * w gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      LABEL_TAC "cont" (cbdlp1_conjunct "continuous_map" th) THEN
      LABEL_TAC "zero" (cbdlp1_pick ["general_linear_group"]
        ["ring_matrix_mul"; "haar_measure"; "open_in"] th) THEN
      LABEL_TAC "rinv" (cbdlp1_pick ["ring_matrix_mul"]
        ["open_in"; "ring_matrix_scalar"; "left_coset"] th) THEN
      LABEL_TAC "hecke" (cbdlp1_pick ["left_coset"; "vsum"] [] th) THEN
      LABEL_TAC "cent" (cbdlp1_pick ["ring_matrix_scalar"] [] th))))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cont" ACCEPT_TAC;
    USE_THEN "zero" ACCEPT_TAC;
    USE_THEN "rinv" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:(lp1_ad)^2^2`; `c:(lp1_lf)^2^2`] THEN STRIP_TAC
        THEN
    USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STA_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    USE_THEN "hecke" (MP_TAC o SPEC `v:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_coset_system; GSYM CONJ_ASSOC] THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    X_GEN_TAC `gx:(lp1_ad)^2^2` THEN DISCH_TAC THEN
    USE_THEN "cent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The determinant of the embedded diag(t,1) (the computation of             *)
(* HECKE_GENERATOR_DET_UNIFORMIZER of FLT/cuspdescent.ml, a file             *)
(* outside the closure of this one, for any unit t).                         *)

let CBDLP1_EMBED_DIAG_DET = prove
 (`!(k:A ring) (v:A->bool) (t:lp1_lf).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) /\ ring_unit
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))) t
        ==> ring_matrix_det (adele_ring k)
              (finite_gl_embedding (k:A ring) (local_gl_embedding
                  (ring_of_integers k) (v:A->bool) (ring_mat2 t (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) (ring_0
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool)))) (ring_1
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))))))) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                 ~(Q = {ring_0 k})}
               (\Q. if Q = v then t
                    else ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m:(lp1_ad)^2^2 = finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2 t (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))))))` THEN
  SUBGOAL_THEN `(m:(lp1_ad)^2^2) IN (group_carrier
      (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))`
      ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
     GPSD_EMBED_HOMOMORPHISM)
       THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                    RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE
   [GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]) THEN
  SUBGOAL_THEN `(m:(lp1_ad)^2^2)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:(lp1_ad)^2^2)$1$2 = ring_0(adele_ring k) /\
    m$2$1 = ring_0(adele_ring k) /\
    m$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    SIMP_TAC[finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  EXPAND_TAC "m" THEN
  SIMP_TAC[finite_gl_embedding; local_gl_embedding;
           LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
  REWRITE_TAC[PAIR_EQ; finite_adele_splice;
              FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

(* The Hecke generator of v is the embedded diag(pg,1) for an irreducible    *)
(* element pg of the completed ring, and the scalar matrix of its            *)
(* determinant is the embedded scalar pg.                                    *)

let CBDLP1_GENERATOR_LOCAL = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k})
        ==> ?pg. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
            ring)) (v:A->bool)) pg /\
                 hecke_generator k v = (finite_gl_embedding (k:A ring)
                     (local_gl_embedding (ring_of_integers k) (v:A->bool)
                     (ring_mat2 ((ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (v:A->bool)) {a |
                     ring_regular (adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_1
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))))))) /\
                 (ring_matrix_scalar (adele_ring (k:A ring)) (ring_matrix_det
                     (adele_ring k) (hecke_generator k (v:A->bool)))) =
                     (finite_gl_embedding (k:A ring) (local_gl_embedding
                     (ring_of_integers k) (v:A->bool) (ring_mat2
                     ((ring_fractionate (adic_completion_ring (ring_of_integers
                     (k:A ring)) (v:A->bool)) {a | ring_regular
                     (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) ((ring_fractionate
                     (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)) {a | ring_regular (adic_completion_ring
                     (ring_of_integers (k:A ring)) (v:A->bool)) a})
                     (pg:num->A->bool)))))`,
  REPEAT STRIP_TAC THEN CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `adic_completion_ring_map (ring_of_integers (k:A ring)) v u0` THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`; `u0:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
    `adic_completion_ring_map (ring_of_integers (k:A ring)) v u0`]
   CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CBDREG3_EMBED_SCALAR] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              can (find_term (fun t ->
                is_const t && fst(dest_const t) = "hecke_generator"))
                (concl th))) THEN
  MATCH_MP_TAC CBDLP1_EMBED_DIAG_DET THEN ASM_REWRITE_TAC[]);;

(* The slices of a member are left invariant under the integral group and    *)
(* are eigenfunctions of the indicators of diag(pu,1) and of the scalar pu   *)
(* (pu the chosen irreducible element) with the eigenvalues ea v and         *)
(* eb v / N(v).                                                              *)

let CBDLP1_MEMBER_EIGEN = prove
 (`!(k:A ring) s0 xc lev s chis nt ea eb chi cht (w:(lp1_ad)^2^2->complex)
     (v:A->bool)
    (gx:(lp1_ad)^2^2).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers
            (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k}) /\ ~(v IN s) /\
        w IN cbd_class_space k s0 xc lev s chis ((nt,ea,eb),chi,cht) /\
        gx IN (group_carrier (general_linear_group(adele_ring (k:A
            ring)):((lp1_ad)^2^2)group))
        ==> (!y x. y IN (local_integral_set (k:A ring) (v:A->bool)) /\ x IN
            (group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group))
                   ==> w(ring_matrix_mul (adele_ring (k:A ring)) (gx)
                       (finite_gl_embedding (k:A ring) (local_gl_embedding
                       (ring_of_integers k) (v:A->bool) (group_inv
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                       (group_mul (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group) y x)))))
                       =
                       w(ring_matrix_mul (adele_ring (k:A ring)) (gx)
                           (finite_gl_embedding (k:A ring) (local_gl_embedding
                           (ring_of_integers k) (v:A->bool) (group_inv
                           (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring))
                           (v:A->bool))):((lp1_lf)^2^2)group) x))))) /\
            (!x. x IN (group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool))):((lp1_lf)^2^2)group))
                 ==> hecke_convolution (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                     (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                     (hecke_indicator (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                     (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                     (ring_mat2 ((ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (v:A->bool)) {a |
                     ring_regular (adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)) a}) (@wq. ring_irreducible
                     (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)) wq)) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_1
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))))) (\z:(lp1_lf)^2^2.
                     (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring
                     (k:A ring)) ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A
                     ring) (local_gl_embedding (ring_of_integers k) (v:A->bool)
                     (group_inv (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group) z))))) x =
                     ea v * w (ring_matrix_mul (adele_ring (k:A ring))
                         ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
                         (local_gl_embedding (ring_of_integers k) (v:A->bool)
                         (group_inv (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group) x)))))
                         /\
            (!x. x IN (group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) (v:A->bool))):((lp1_lf)^2^2)group))
                 ==> hecke_convolution (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                     (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                     (hecke_indicator (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                     (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                     (ring_mat2 ((ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (v:A->bool)) {a |
                     ring_regular (adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)) a}) (@wq. ring_irreducible
                     (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)) wq)) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) (ring_0
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool)))) ((ring_fractionate
                     (adic_completion_ring (ring_of_integers (k:A ring))
                     (v:A->bool)) {a | ring_regular (adic_completion_ring
                     (ring_of_integers (k:A ring)) (v:A->bool)) a}) (@wq.
                     ring_irreducible (adic_completion_ring (ring_of_integers
                     (k:A ring)) (v:A->bool)) wq)))) (\z:(lp1_lf)^2^2.
                     (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring
                     (k:A ring)) ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A
                     ring) (local_gl_embedding (ring_of_integers k) (v:A->bool)
                     (group_inv (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) (v:A->bool))):((lp1_lf)^2^2)group) z))))) x =
                     (inv(Cx(&(ideal_norm (ring_of_integers (k:A ring))
                         (v:A->bool)))) * eb v) * w (ring_matrix_mul
                         (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
                         (finite_gl_embedding (k:A ring) (local_gl_embedding
                         (ring_of_integers k) (v:A->bool) (group_inv
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                         x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDLP1_PLACE_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_GENERATOR_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:num->A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "scal")))) THEN
  MP_TAC(SPEC_ALL CBDLP1_MEMBER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "scal" (fun sc -> USE_THEN "gen" (fun ge ->
    REWRITE_TAC[sc; ge])) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "rinv" (el 2 cs) THEN LABEL_TAC "kinv" (el 3 cs) THEN
    X_CHOOSE_THEN `repsw:num->(lp1_ad)^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "sysw") (LABEL_TAC "eqw")) (el 4 cs) THEN
    LABEL_TAC "cent" (el 5 cs)) THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))`; `(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
      `pg:num->A->bool`]
    CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
       `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
       ring)) (v:A->bool)) wq)`; `pg:num->A->bool`; `(local_integral_set (k:A
       ring) (v:A->bool))`;
    `complex_ring`] CBDANN2_INDICATOR_ASSOCIATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
  SUBGOAL_THEN `group_homomorphism ((general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))):((lp1_lf)^2^2)group),(general_linear_group(adele_ring (k:A
      ring)):((lp1_ad)^2^2)group)) (\x:(lp1_lf)^2^2. finite_gl_embedding (k:A
      ring) (local_gl_embedding (ring_of_integers k) (v:A->bool) x))`
  (LABEL_TAC "ehom") THENL
   [MATCH_ACCEPT_TAC GPSD_EMBED_HOMOMORPHISM; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN (group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))):((lp1_lf)^2^2)group)) ==> finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) (v:A->bool) (x)) IN
       (group_carrier (general_linear_group(adele_ring (k:A
       ring)):((lp1_ad)^2^2)group))) /\
    (!x y. x IN (group_carrier (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))):((lp1_lf)^2^2)group)) /\ y IN (group_carrier
        (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))
           ==> finite_gl_embedding (k:A ring) (local_gl_embedding
               (ring_of_integers k) (v:A->bool) (group_mul
               (general_linear_group (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
               x y)) = ring_matrix_mul (adele_ring (k:A ring))
               (finite_gl_embedding (k:A ring) (local_gl_embedding
               (ring_of_integers k) (v:A->bool) (x))) (finite_gl_embedding (k:A
               ring) (local_gl_embedding (ring_of_integers k) (v:A->bool)
               (y))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ehom" MP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CBDLP1_GA_MUL] THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:(lp1_ad)^2^2. a IN (group_carrier (general_linear_group(adele_ring
       (k:A ring)):((lp1_ad)^2^2)group)) /\ b IN (group_carrier
       (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)) ==>
       ring_matrix_mul (adele_ring (k:A ring)) (a) (b) IN (group_carrier
       (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))`
  (LABEL_TAC "gamc") THENL
   [REWRITE_TAC[GSYM CBDLP1_GA_MUL] THEN SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c:(lp1_ad)^2^2. a IN (group_carrier (general_linear_group(adele_ring
       (k:A ring)):((lp1_ad)^2^2)group)) /\ b IN (group_carrier
       (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)) /\ c
       IN (group_carrier (general_linear_group(adele_ring (k:A
       ring)):((lp1_ad)^2^2)group))
          ==> ring_matrix_mul (adele_ring (k:A ring)) (a) (ring_matrix_mul
              (adele_ring (k:A ring)) (b) (c)) = ring_matrix_mul (adele_ring
              (k:A ring)) (ring_matrix_mul (adele_ring (k:A ring)) (a) (b))
              (c)`
  (LABEL_TAC "gama") THENL
   [REWRITE_TAC[GSYM CBDLP1_GA_MUL] THEN SIMP_TAC[GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x. y IN (local_integral_set (k:A ring) (v:A->bool)) /\ x IN
       (group_carrier (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))
          ==> (w:(lp1_ad)^2^2->complex)
              (ring_matrix_mul (adele_ring (k:A ring)) (gx)
                  (finite_gl_embedding (k:A ring) (local_gl_embedding
                  (ring_of_integers k) (v:A->bool) (group_inv
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring))
                  (v:A->bool))):((lp1_lf)^2^2)group) (group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring))
                  (v:A->bool))):((lp1_lf)^2^2)group) y x))))) =
              w(ring_matrix_mul (adele_ring (k:A ring)) (gx)
                  (finite_gl_embedding (k:A ring) (local_gl_embedding
                  (ring_of_integers k) (v:A->bool) (group_inv
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring))
                  (v:A->bool))):((lp1_lf)^2^2)group) x))))`
  (LABEL_TAC "sinv") THENL
   [MP_TAC(ISPECL
     [`(general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
         `(general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)`;
         `(local_integral_set (k:A ring) (v:A->bool))`; `(\x:(lp1_lf)^2^2.
         finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
         k) (v:A->bool) x))`; `w:(lp1_ad)^2^2->complex`; `gx:(lp1_ad)^2^2`]
     HECKE_ACTION_SLICE_LEFT_INVARIANT) THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; CBDLP1_GA_MUL] THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))):((lp1_lf)^2^2)group))
        ==> (ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
            (finite_gl_embedding (k:A ring) (local_gl_embedding
            (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) x)))) IN (group_carrier
            (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))
            /\ ring_matrix (adele_ring k) (ring_matrix_mul (adele_ring (k:A
            ring)) ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
            (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
            x))))`
  (LABEL_TAC "gy") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "gamc" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sinv" ACCEPT_TAC;
    X_GEN_TAC `x:(lp1_lf)^2^2` THEN DISCH_TAC THEN
    USE_THEN "gy" (MP_TAC o SPEC `x:(lp1_lf)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] GPS_COSET_SYSTEM) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `reps0:num->(lp1_ad)^2^2`
      (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "sys0"))) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `rl:num->(lp1_lf)^2^2` (LABEL_TAC "rl")) THEN
    USE_THEN "sys0" (MP_TAC o SPECL
     [`s:(A->bool)->bool`; `lev:(lp1_ad)^2^2->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sysl")] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:(lp1_ad)^2^2->bool`; `v:A->bool`;
      `(0..(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))`;
          `reps0:num->(lp1_ad)^2^2`; `rl:num->(lp1_lf)^2^2`; `(ring_mat2
          ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))))`]
     STA_COSET_SYSTEM_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "locsys")] THEN
    MP_TAC(ISPECL
     [`(general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
         `(local_integral_set (k:A ring) (v:A->bool))`; `(ring_mat2
         ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
         (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)))))`; `(0..(ideal_norm (ring_of_integers (k:A ring))
         (v:A->bool)))`; `rl:num->(lp1_lf)^2^2`; `(\z:(lp1_lf)^2^2.
         (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring (k:A ring))
         ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
         (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
         z)))))`;
      `x:(lp1_lf)^2^2`] HECKE_CONVOLUTION_INDICATOR_LEFT) THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; FINITE_NUMSEG] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool))) (\i.
         (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring (k:A ring))
         ((ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
         (finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
         k) (v:A->bool) (group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) x))))) ((reps0:num->(lp1_ad)^2^2)
         i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "rl" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV; GROUP_MUL] THEN
      TRY(USE_THEN "gama" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]);
      MP_TAC(ISPECL
       [`(general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)`;
           `lev:(lp1_ad)^2^2->bool`; `(finite_gl_embedding (k:A ring)
           (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2
           ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
           ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
           (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool))
           (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
           ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           (v:A->bool)))))))`; `(0..(ideal_norm (ring_of_integers (k:A ring))
           (v:A->bool)))`;
        `repsw:num->(lp1_ad)^2^2`; `(0..(ideal_norm (ring_of_integers (k:A
            ring)) (v:A->bool)))`; `reps0:num->(lp1_ad)^2^2`;
            `w:(lp1_ad)^2^2->complex`;
        `(ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
            (finite_gl_embedding (k:A ring) (local_gl_embedding
            (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) x))))`]
            HECKE_COSET_SYSTEM_SUM_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[CBDLP1_GA_MUL]; ALL_TAC] THEN
      REWRITE_TAC[CBDLP1_GA_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "eqw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:(lp1_lf)^2^2` THEN DISCH_TAC THEN
    USE_THEN "gy" (MP_TAC o SPEC `x:(lp1_lf)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `left_coset (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))):((lp1_lf)^2^2)group) (ring_mat2 ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) a}) (pg:num->A->bool))) (local_integral_set (k:A ring)
        (v:A->bool)) = right_coset (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
        (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
        (pg:num->A->bool)) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_0
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)))) ((ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
        (pg:num->A->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LEFT_COSET_EQ_RIGHT_COSET_CENTRAL THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
        STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
      SIMP_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
         `(local_integral_set (k:A ring) (v:A->bool))`; `complex_ring`;
         `(ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers
         (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool))
         (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) a}) (pg:num->A->bool)))`; `(\z:(lp1_lf)^2^2.
         (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring (k:A ring))
         ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
         (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
         z)))))`; `x:(lp1_lf)^2^2`]
     HECKE_CONVOLUTION_INDICATOR_NORMALIZER_LEFT) THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; COMPLEX_RING_CLAUSES;
                    IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers k)
         (v:A->bool) (group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) (group_mul (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) (group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) (ring_mat2 ((ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) a}) (pg:num->A->bool)))) x))) =
      ring_matrix_mul (adele_ring (k:A ring)) (finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group) x)))
          ((finite_gl_embedding (k:A ring) (local_gl_embedding
          (ring_of_integers k) (v:A->bool) (ring_mat2 ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (pg:num->A->bool))))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (gx) (ring_matrix_mul (adele_ring
         (k:A ring)) (finite_gl_embedding (k:A ring) (local_gl_embedding
         (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) x))) ((finite_gl_embedding (k:A
         ring) (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2
         ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
         (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) a}) (pg:num->A->bool))))))) =
      ring_matrix_mul (adele_ring (k:A ring)) ((finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2
          ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool))
          (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) a}) (pg:num->A->bool)))))) ((ring_matrix_mul (adele_ring
          (k:A ring)) ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
          x)))))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_matrix_mul (adele_ring (k:A ring))
         ((ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
         (finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
         k) (v:A->bool) (group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool))):((lp1_lf)^2^2)group) x))))) ((finite_gl_embedding (k:A
         ring) (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2
         ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
         (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
         (v:A->bool)) a}) (pg:num->A->bool))))))` THEN CONJ_TAC THENL
       [USE_THEN "gama" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
        USE_THEN "scal" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
        ASM_REWRITE_TAC[RING_MATRIX_DET]];
      ALL_TAC] THEN
    USE_THEN "cent" (MP_TAC o SPEC `(ring_matrix_mul (adele_ring (k:A ring))
        ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring) (local_gl_embedding
        (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))):((lp1_lf)^2^2)group) x))))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;


(* ========================================================================= *)
(* Transfer. For two functions with unit factorizations over the same set    *)
(* that differ only at v, where the first has the spherical component a and  *)
(* the second the convolution of a with a spherical y: conv_op of the second *)
(* is the action of y on conv_op of the first. Proof: a function f0 with the *)
(* unit at v (STF_TENSOR_UNIT_FACTORIZATION); the bridge over the left       *)
(* cosets (STA_HECKE_BRIDGE_LEFT) for both functions; conv_op k f0 w is      *)
(* right invariant under the embedded integral group because f0 is           *)
(* bi-invariant under it; the action is multiplicative                       *)
(* (HECKE_ACTION_COMPOSE) and the algebra is commutative.                    *)
(* ========================================================================= *)

(* The indicator of the integral group is spherical and is the indicator of  *)
(* the double coset of the identity.                                         *)

let CBDLP1_UNIT_FUNCTION = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k})
        ==> (\x:(lp1_lf)^2^2. if x IN (local_integral_set (k:A ring)
            (v:A->bool)) then Cx(&1) else Cx(&0)) IN (cbd_local_spherical (k:A
            ring) (v:A->bool)) /\ (\x:(lp1_lf)^2^2. if x IN (local_integral_set
            (k:A ring) (v:A->bool)) then Cx(&1) else Cx(&0)) = hecke_indicator
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
            (local_integral_set (k:A ring) (v:A->bool)) complex_ring (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC STA_UNIT_SPHERICAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[DOUBLE_COSET_ID; STF_LOCAL_INTEGRAL_SET_SUBGROUP]]);;

(* A function with a unit factorization whose component at v is bi-invariant *)
(* under the integral group is bi-invariant under its embedding.             *)

let CBDLP1_UNIT_BI_INVARIANT = prove
 (`!(k:A ring) s1 (v:A->bool) (f0:(lp1_ad)^2^2->complex) fa fq fs c gx.
        number_field k /\ FINITE s1 /\ v IN s1 /\ (!q. q IN s1 ==> prime_ideal
            (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s1 f0 fa fq fs /\
        (!y x. y IN (local_integral_set (k:A ring) (v:A->bool)) /\ x IN
            (group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group))
               ==> fs v (group_mul (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))):((lp1_lf)^2^2)group) y x) = fs v x /\
                   fs v (group_mul (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group) x y) = fs
                       v x) /\
        c IN (local_integral_set (k:A ring) (v:A->bool)) /\ gx IN
            (group_carrier (general_linear_group(adele_ring (k:A
            ring)):((lp1_ad)^2^2)group))
        ==> f0(ring_matrix_mul (adele_ring (k:A ring)) (finite_gl_embedding
            (k:A ring) (local_gl_embedding (ring_of_integers k) (v:A->bool)
            (c))) (gx)) = f0 gx /\
            f0(ring_matrix_mul (adele_ring (k:A ring)) (gx)
                (finite_gl_embedding (k:A ring) (local_gl_embedding
                (ring_of_integers k) (v:A->bool) (c)))) = f0 gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kinv")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  USE_THEN "pr" (MP_TAC o SPEC `v:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(c:(lp1_lf)^2^2) IN (group_carrier (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))):((lp1_lf)^2^2)group))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
     STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:(lp1_ad)^2^2`]
      STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:(lp1_ad)^2^2`; `c:(lp1_lf)^2^2`]
    STA_EMBED_MUL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:(lp1_ad)^2^2`; `c:(lp1_lf)^2^2`]
    STA_MUL_EMBED_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `v:A->bool`; `f0:(lp1_ad)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
        `fq:((A->bool)->lp1_lf)^2^2->complex`;
        `fs:(A->bool)->(lp1_lf)^2^2->complex`; `gx:(lp1_ad)^2^2`]
   CBDREG3_UNIT_FACT_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex` (LABEL_TAC "at")) THEN
  USE_THEN "at" (MP_TAC o SPEC `gx:(lp1_ad)^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e1")] THEN
  (CONJ_TAC THENL
    [USE_THEN "at" (MP_TAC o SPEC `ring_matrix_mul (adele_ring (k:A ring))
        (finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
        k) (v:A->bool) ((c:(lp1_lf)^2^2)))) ((gx:(lp1_ad)^2^2))`);
     USE_THEN "at" (MP_TAC o SPEC
       `ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
           (finite_gl_embedding (k:A ring) (local_gl_embedding
           (ring_of_integers k) (v:A->bool) ((c:(lp1_lf)^2^2))))`)]) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  ASM_SIMP_TAC[] THEN TRY(DISCH_THEN SUBST1_TAC) THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM(ISPEC `(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)))` STA_GL_MUL)] THEN
  ASM_SIMP_TAC[]);;

(* Hence conv_op of such a function is right invariant under the embedded    *)
(* integral group (STF_CONV_OP_INVARIANT).                                   *)

let CBDLP1_CONV_OP_UNIT_INVARIANT = prove
 (`!(k:A ring) s1 (v:A->bool) (f0:(lp1_ad)^2^2->complex) fa fq fs
     (w:(lp1_ad)^2^2->complex) c gx.
        number_field k /\ FINITE s1 /\ v IN s1 /\ (!q. q IN s1 ==> prime_ideal
            (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s1 f0 fa fq fs /\
        fs v IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ c IN
            (local_integral_set (k:A ring) (v:A->bool)) /\ gx IN (group_carrier
            (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))
        ==> conv_op k f0 w (ring_matrix_mul (adele_ring (k:A ring)) (gx)
            (finite_gl_embedding (k:A ring) (local_gl_embedding
            (ring_of_integers k) (v:A->bool) (c)))) = conv_op k f0 w gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sph")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `IMAGE (\x:(lp1_lf)^2^2. finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) (v:A->bool) x))
       (local_integral_set (k:A ring) (v:A->bool))`;
       `f0:(lp1_ad)^2^2->complex`; `w:(lp1_ad)^2^2->complex`]
   STF_CONV_OP_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`
          THEN
      REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STF_LOCAL_INTEGRAL_SET_SUBGROUP];
      REWRITE_TAC[is_bi_invariant_under; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  FORALL_IN_IMAGE] THEN
      REWRITE_TAC[CBDLP1_GA_MUL] THEN
      X_GEN_TAC `c1:(lp1_lf)^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `g1:(lp1_ad)^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDLP1_UNIT_BI_INVARIANT THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
           `fq:((A->bool)->lp1_lf)^2^2->complex`;
           `fs:(A->bool)->(lp1_lf)^2^2->complex`] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sph" MP_TAC THEN
      REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM] THEN
      SIMP_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `c:(lp1_lf)^2^2` THEN
    ASM_REWRITE_TAC[]]);;

(* The bridge over the left cosets as an action of the component at v.       *)

let CBDLP1_BRIDGE_ACTION = prove
 (`!(k:A ring) s1 (v:A->bool) (f:(lp1_ad)^2^2->complex) fa fq fs
     (f0:(lp1_ad)^2^2->complex) fq0
    (w:(lp1_ad)^2^2->complex) gx.
        number_field k /\ prime_ideal (ring_of_integers (k:A ring)) (v:A->bool)
            /\ ~(v = {ring_0 k}) /\ v IN s1 /\ FINITE s1 /\ (!q. q IN s1 ==>
            prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}))
            /\
        is_unit_factorization k s1 f fa fq fs /\ fs v IN (cbd_local_spherical
            (k:A ring) (v:A->bool)) /\
        is_unit_factorization k s1 f0 fa fq0
          (\q. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set (k:A
              ring) (v:A->bool)) then Cx(&1) else Cx(&0)) else fs q) /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)),euclidean) w /\ gx IN (group_carrier
            (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))
        ==> conv_op k f w gx = hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (fs v) (\z:(lp1_lf)^2^2. conv_op (k:A
            ring) (f0:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex)
            (ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
            (finite_gl_embedding (k:A ring) (local_gl_embedding
            (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) z))))) (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `v:A->bool`; `f:(lp1_ad)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
        `fq:((A->bool)->lp1_lf)^2^2->complex`;
        `fs:(A->bool)->(lp1_lf)^2^2->complex`; `f0:(lp1_ad)^2^2->complex`;
        `fq0:((A->bool)->lp1_lf)^2^2->complex`;
    `w:(lp1_ad)^2^2->complex`; `gx:(lp1_ad)^2^2`] STA_HECKE_BRIDGE_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
       `(local_integral_set (k:A ring) (v:A->bool))`;
       `(fs:(A->bool)->(lp1_lf)^2^2->complex) v`; `(\z:(lp1_lf)^2^2. conv_op
       (k:A ring) (f0:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex)
       (ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
       (finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers k)
       (v:A->bool) (group_inv (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))):((lp1_lf)^2^2)group) z)))))`; `(group_id
       (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`]
   HECKE_CONVOLUTION_AS_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GROUP_ID;
                    GSYM cbd_local_spherical];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:(lp1_lf)^2^2->bool` THEN DISCH_TAC
      THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
      `(fs:(A->bool)->(lp1_lf)^2^2->complex) v`; `c:(lp1_lf)^2^2->bool`]
    STA_COSET_REP_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV; GROUP_INV_INV]);;

let CBDLP1_TRANSFER = prove
 (`!(k:A ring) s lev s1 (v:A->bool) (f:(lp1_ad)^2^2->complex) fa fq fs
     (f':(lp1_ad)^2^2->complex) fq'
    y (w:(lp1_ad)^2^2->complex) gx.
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers
            (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k}) /\ v IN s1 /\
        FINITE s1 /\ (!q. q IN s1 ==> prime_ideal (ring_of_integers (k:A ring))
            q /\ ~(q = {ring_0 k})) /\
        is_unit_factorization k s1 f fa fq fs /\
        fs v IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ y IN
            (cbd_local_spherical (k:A ring) (v:A->bool)) /\
        is_unit_factorization k s1 f' fa fq'
          (\q. if q = v then hecke_convolution (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
              (v:A->bool)) complex_ring (fs v) y else fs q) /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)),euclidean) w /\ gx IN (group_carrier
            (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))
        ==> conv_op k f' w gx = hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring y (\z:(lp1_lf)^2^2. conv_op (k:A ring)
            (f:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex)
            (ring_matrix_mul (adele_ring (k:A ring)) ((gx:(lp1_ad)^2^2))
            (finite_gl_embedding (k:A ring) (local_gl_embedding
            (ring_of_integers k) (v:A->bool) (group_inv (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) z))))) (group_id
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 (LABEL_TAC "ff")
   (CONJUNCTS_THEN2 (LABEL_TAC "sa") (CONJUNCTS_THEN2 (LABEL_TAC "sy")
   (CONJUNCTS_THEN2 (LABEL_TAC "ff'") (CONJUNCTS_THEN2 (LABEL_TAC "cont")
   ASSUME_TAC)))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_UNIT_FUNCTION) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "usph" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `hecke_convolution (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
       (local_integral_set (k:A ring) (v:A->bool)) complex_ring
       ((fs:(A->bool)->(lp1_lf)^2^2->complex) v) y IN (cbd_local_spherical (k:A
       ring) (v:A->bool)) /\
    hecke_convolution (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
        (local_integral_set (k:A ring) (v:A->bool)) complex_ring y
        ((fs:(A->bool)->(lp1_lf)^2^2->complex) v) = hecke_convolution
        (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
        (local_integral_set (k:A ring) (v:A->bool)) complex_ring (fs v) y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "sa" MP_TAC THEN USE_THEN "sy" MP_TAC THEN
      REWRITE_TAC[cbd_local_spherical] THEN REPEAT DISCH_TAC THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
      MATCH_MP_TAC STA_LOCAL_HECKE_COMM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(lp1_ad)^2^2->bool`;
    `s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
    `\q:A->bool. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set
        (k:A ring) (v:A->bool)) then Cx(&1) else Cx(&0)) else
        (fs:(A->bool)->(lp1_lf)^2^2->complex) q`]
   STF_TENSOR_UNIT_FACTORIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
     [USE_THEN "ff" (MP_TAC o MATCH_MP STA_UNIT_FACT) THEN SIMP_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `p:A->bool = v` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC STF_LOCAL_UNIT_TEST_FN THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ASM_REWRITE_TAC[] THEN
        USE_THEN "ff" MP_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:(lp1_ad)^2^2->complex` (X_CHOOSE_THEN
      `fq0:((A->bool)->lp1_lf)^2^2->complex`
    (LABEL_TAC "f0" o CONJUNCT2))) THEN
  SUBGOAL_THEN
   `is_unit_factorization (k:A ring) s1 (f0:(lp1_ad)^2^2->complex) fa fq0
      (\q. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set (k:A
          ring) (v:A->bool)) then Cx(&1) else Cx(&0))
           else (\q. if q = v then hecke_convolution (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
               (k:A ring) (v:A->bool)) complex_ring
               ((fs:(A->bool)->(lp1_lf)^2^2->complex) v) y else fs q) q)`
  (LABEL_TAC "f0'") THENL
   [SUBGOAL_THEN
     `(\q:A->bool. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set
         (k:A ring) (v:A->bool)) then Cx(&1) else Cx(&0))
           else (\q. if q = v then hecke_convolution (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
               (k:A ring) (v:A->bool)) complex_ring
               ((fs:(A->bool)->(lp1_lf)^2^2->complex) v) y else fs q) q) =
      (\q. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set (k:A
          ring) (v:A->bool)) then Cx(&1) else Cx(&0)) else fs q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "f0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gy. gy IN (group_carrier (general_linear_group(adele_ring (k:A
       ring)):((lp1_ad)^2^2)group))
         ==> conv_op (k:A ring) (f:(lp1_ad)^2^2->complex)
             (w:(lp1_ad)^2^2->complex) gy =
             hecke_convolution (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                 ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                 (k:A ring) (v:A->bool)) complex_ring
                 ((fs:(A->bool)->(lp1_lf)^2^2->complex) v)
               (\z:(lp1_lf)^2^2. conv_op k (f0:(lp1_ad)^2^2->complex) w
                   (ring_matrix_mul (adele_ring (k:A ring)) (gy)
                       (finite_gl_embedding (k:A ring) (local_gl_embedding
                       (ring_of_integers k) (v:A->bool) (group_inv
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group) z)))))
                       (group_id (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`
  (LABEL_TAC "act") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDLP1_BRIDGE_ACTION THEN
    MAP_EVERY EXISTS_TAC
     [`s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
         `fq:((A->bool)->lp1_lf)^2^2->complex`;
         `fq0:((A->bool)->lp1_lf)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `v:A->bool`; `f':(lp1_ad)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
        `fq':((A->bool)->lp1_lf)^2^2->complex`;
    `\q:A->bool. if q = v then hecke_convolution (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
        (v:A->bool)) complex_ring ((fs:(A->bool)->(lp1_lf)^2^2->complex) v) y
        else fs q`;
    `f0:(lp1_ad)^2^2->complex`; `fq0:((A->bool)->lp1_lf)^2^2->complex`;
        `w:(lp1_ad)^2^2->complex`; `gx:(lp1_ad)^2^2`]
   CBDLP1_BRIDGE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)`;
       `(general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)`;
       `(local_integral_set (k:A ring) (v:A->bool))`; `(\x:(lp1_lf)^2^2.
       finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers k)
       (v:A->bool) x))`; `y:(lp1_lf)^2^2->complex`;
       `(fs:(A->bool)->(lp1_lf)^2^2->complex) v`;
    `conv_op (k:A ring) (f0:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex)`;
    `conv_op (k:A ring) (f:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex)`;
        `gx:(lp1_ad)^2^2`]
   HECKE_ACTION_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM; STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                    GSYM cbd_local_spherical; CBDLP1_GA_MUL] THEN
    MAP_EVERY X_GEN_TAC [`x:(lp1_ad)^2^2`; `c:(lp1_lf)^2^2`] THEN STRIP_TAC
        THEN
    MATCH_MP_TAC CBDLP1_CONV_OP_UNIT_INVARIANT THEN
    MAP_EVERY EXISTS_TAC
     [`s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
         `fq0:((A->bool)->lp1_lf)^2^2->complex`;
      `\q:A->bool. if q = v then (\x:(lp1_lf)^2^2. if x IN (local_integral_set
          (k:A ring) (v:A->bool)) then Cx(&1) else Cx(&0)) else
          (fs:(A->bool)->(lp1_lf)^2^2->complex) q`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CBDLP1_GA_MUL] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;


(* ========================================================================= *)
(* The action of the spherical Hecke algebra at v on a class space.          *)
(* ========================================================================= *)

(* If the parameter eb v is 0 the member is 0 (the scalar pg at v is         *)
(* invertible and acts by eb v / N(v)).                                      *)

let CBDLP1_MEMBER_ZERO = prove
 (`!(k:A ring) s0 xc lev s chis nt ea eb chi cht (w:(lp1_ad)^2^2->complex)
     (v:A->bool).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers
            (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k}) /\ ~(v IN s) /\
        w IN cbd_class_space k s0 xc lev s chis ((nt,ea,eb),chi,cht) /\
        eb v = Cx(&0)
        ==> w = (\gx. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDLP1_MEMBER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "zero" (el 1 cs) THEN LABEL_TAC "cent" (el 5 cs)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:(lp1_ad)^2^2` THEN
  ASM_CASES_TAC `(gx:(lp1_ad)^2^2) IN (group_carrier
      (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))` THENL
   [ALL_TAC; USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CBDLP1_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP1_GENERATOR_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:num->A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "scal")))) THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))`; `(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})`;
      `pg:num->A->bool`]
    CBDH_GL2_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(finite_gl_embedding (k:A ring) (local_gl_embedding
      (ring_of_integers k) (v:A->bool) (ring_mat2 ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) a}) (pg:num->A->bool))))) IN (group_carrier
      (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cent" (MP_TAC o SPEC
   `group_mul (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group)
       (group_inv (general_linear_group(adele_ring (k:A
       ring)):((lp1_ad)^2^2)group) (finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) (v:A->bool) (ring_mat2
       ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)) a}) (pg:num->A->bool)) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
       ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)) a}) (pg:num->A->bool)))))) (gx:(lp1_ad)^2^2)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  USE_THEN "scal" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM CBDLP1_GA_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID;
               COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]);;

(* A character of the spherical Hecke algebra with the values ea v and       *)
(* eb v / N(v) at the two generators gives the action on the members.        *)

let CBDLP1_MEMBER_ACTION = prove
 (`!(k:A ring) s0 xc lev s chis nt ea eb chi cht (w:(lp1_ad)^2^2->complex)
     (v:A->bool)
    (sig:((lp1_lf)^2^2->complex)->complex) y (gx:(lp1_ad)^2^2).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers
            (k:A ring)) (v:A->bool) /\ ~(v = {ring_0 k}) /\ ~(v IN s) /\
        w IN cbd_class_space k s0 xc lev s chis ((nt,ea,eb),chi,cht) /\
        (!y1 y2. y1 IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ y2 IN
            (cbd_local_spherical (k:A ring) (v:A->bool))
                 ==> sig(\z. y1 z + y2 z) = sig y1 + sig y2 /\
                     sig(hecke_convolution (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                         (local_integral_set (k:A ring) (v:A->bool))
                         complex_ring y1 y2) = sig y1 * sig y2) /\
        (!c y. y IN (cbd_local_spherical (k:A ring) (v:A->bool)) ==> sig(\z. c
            * y z) = c * sig y) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group))) = Cx(&1) /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))))) = ea v /\
        sig(hecke_indicator (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring (ring_mat2 ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a
            | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool)) a}) (@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool)) wq)))) =
            inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) (v:A->bool)))) *
            eb v /\
        y IN (cbd_local_spherical (k:A ring) (v:A->bool)) /\ gx IN
            (group_carrier (general_linear_group(adele_ring (k:A
            ring)):((lp1_ad)^2^2)group))
        ==> hecke_convolution (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set (k:A ring)
            (v:A->bool)) complex_ring y (\z:(lp1_lf)^2^2.
            (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring (k:A ring))
            ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
            (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
            z))))) (group_id (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (v:A->bool))):((lp1_lf)^2^2)group)) = sig y * w gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "sT")
   (CONJUNCTS_THEN2 (LABEL_TAC "sR")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))))) THEN
  CBDLP1_PLACE_TAC THEN
  MP_TAC(SPEC_ALL CBDLP1_MEMBER_EIGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sinv")
   (CONJUNCTS_THEN2 (LABEL_TAC "eT") (LABEL_TAC "eR"))) THEN
  MP_TAC(ISPECL (cbdlp1_place_terms @ [`sig:((lp1_lf)^2^2->complex)->complex`;
      `(\z:(lp1_lf)^2^2. (w:(lp1_ad)^2^2->complex) (ring_matrix_mul (adele_ring
      (k:A ring)) ((gx:(lp1_ad)^2^2)) (finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (v:A->bool) (group_inv
      (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
      z)))))`])
    GL2_HECKE_EIGENFUNCTION_CHARACTER) THEN
  REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE; GSYM cbd_local_spherical] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:(lp1_lf)^2^2->complex`; `(group_id
      (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GROUP_INV_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM CBDLP1_GA_MUL] THEN ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* ========================================================================= *)
(* LP_SPHERICAL_CHARACTER: one functional sig for (k,v,av,bv);               *)
(* if bv is not 0 it is                                                      *)
(* the character of the spherical Hecke algebra with the values of the       *)
(* power sums and of the scalars; and on every class space with the          *)
(* parameters av, bv at v, replacing a spherical component by its            *)
(* convolution with y multiplies conv_op by sig y.                           *)
(* ========================================================================= *)

let LP_SPHERICAL_CHARACTER = prove
 (`!(k:A ring) (v:A->bool) (av:complex) (bv:complex).
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k})
     ==> ?sig:((lp1_lf)^2^2->complex)->complex.
          (~(bv = Cx(&0))
           ==> (!y1 y2.
                   y1 IN cbd_local_spherical k v /\
                   y2 IN cbd_local_spherical k v
                   ==> sig(hecke_convolution (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                       (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                       y1 y2) = sig y1 * sig y2 /\
                       sig(\z. y1 z + y2 z) = sig y1 + sig y2) /\
               (!c y. y IN cbd_local_spherical k v
                      ==> sig(\z. c * y z) = c * sig y) /\
               (!n. sig(cbd_hecke_power_sum k v n) =
                    satake_pow complex_ring n av bv) /\
               (!pr n.
                   ring_irreducible (adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool)) pr
                   ==> sig(hecke_indicator (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                       (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)))
                       ((ring_fractionate (adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)) {a |
                       ring_regular (adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool)) a}) (pr:num->A->bool)) n)
                       (ring_0 (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_0
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool)))) (ring_pow
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))) ((ring_fractionate
                       (adic_completion_ring (ring_of_integers (k:A ring))
                       (v:A->bool)) {a | ring_regular (adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)) a})
                       (pr:num->A->bool)) n))) =
                       (inv(Cx(&(ideal_norm (ring_of_integers k) v))) *
                        bv) pow n)) /\
          (!alpha beta s0 xc md lev s nt ea eb chi cht w s1 f fa fq fs
            f' fq' y.
              is_slab_fundamental_domain k alpha beta s0 /\
              hecke_character k xc /\ has_modulus k xc md /\
              cbd_level k s lev /\ ~(v IN s) /\ ea v = av /\ eb v = bv /\
              w IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                     ((nt,ea,eb),chi,cht) /\
              v IN s1 /\
              cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
              is_unit_factorization k s1 f fa fq fs /\
              fs v IN cbd_local_spherical k v /\
              y IN cbd_local_spherical k v /\
              cbd_pure_test_fn k (cbd_ktypes k) lev s1 f' /\
              is_unit_factorization k s1 f' fa fq'
                (\q. if q = v then hecke_convolution (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) (v:A->bool))):((lp1_lf)^2^2)group)
                    (local_integral_set (k:A ring) (v:A->bool)) complex_ring
                    (fs v) y else fs q)
              ==> conv_op k f' w = (\gx. sig y * conv_op k f w gx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `bv = Cx(&0)` THENL
   [EXISTS_TAC `\y:(lp1_lf)^2^2->complex. Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(INST
     [`cbd_ktypes (k:A ring)`,
      `chis:((A->real)->complex^2^2->complex)->bool`]
     (SPEC_ALL CBDLP1_MEMBER_ZERO)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[STA_CONV_OP_FUN_ZERO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `av:complex`; `bv:complex`]
    CBDLP1_CHARACTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sig:((lp1_lf)^2^2->complex)->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "sT")
   (LABEL_TAC "sR")))))) THEN
  EXISTS_TAC `sig:((lp1_lf)^2^2->complex)->complex` THEN CONJ_TAC THENL
   [TRY DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y1:(lp1_lf)^2^2->complex`;
         `y2:(lp1_lf)^2^2->complex`] THEN STRIP_TAC THEN
      USE_THEN "hom" (MP_TAC o SPECL [`y1:(lp1_lf)^2^2->complex`;
          `y2:(lp1_lf)^2^2->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      USE_THEN "lin" ACCEPT_TAC;
      MATCH_MP_TAC CBDLP1_CHARACTER_POWER_SUM THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`pr:num->A->bool`; `n:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDLP1_CHARACTER_SCALAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:(lp1_ad)^2^2` THEN
  ASM_CASES_TAC `(gx:(lp1_ad)^2^2) IN (group_carrier
      (general_linear_group(adele_ring (k:A ring)):((lp1_ad)^2^2)group))` THENL
   [ALL_TAC; ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]] THEN
  FIRST_ASSUM(fun th ->
    let th' = REWRITE_RULE[cbd_pure_test_fn] th in
    ASSUME_TAC(CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  MP_TAC(SPEC_ALL CBDLP1_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) (f:(lp1_ad)^2^2->complex) (w:(lp1_ad)^2^2->complex) IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_STABLE THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`] THEN
    ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN];
    ALL_TAC] THEN
  MP_TAC(INST
   [`cbd_ktypes (k:A ring)`,
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `conv_op (k:A ring) (f:(lp1_ad)^2^2->complex)
        (w:(lp1_ad)^2^2->complex)`,`w:(lp1_ad)^2^2->complex`]
   (SPEC_ALL CBDLP1_MEMBER_ACTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* The statements.                                                           *)
(* ========================================================================= *)

(* The case where the member is 0: both sides of the three statements are    *)
(* the zero function.                                                        *)

(* The variables of the class data, in the order of the last clause of      *)
(* LP_SPHERICAL_CHARACTER.                                                   *)

let cbdlp1_class_vars =
 [`alpha:real`; `beta:real`; `s0:(lp1_ad)^2^2->bool`; `xc:lp1_ad->complex`;
  `md:real`; `lev:(lp1_ad)^2^2->bool`; `s:(A->bool)->bool`; `nt:A->bool`;
  `ea:(A->bool)->complex`; `eb:(A->bool)->complex`;
  `chi:(A->real)->complex^2^2->complex`;
  `cht:(((A->complex)->complex)^2^2->complex)->complex`;
  `w:(lp1_ad)^2^2->complex`; `s1:(A->bool)->bool`; `f:(lp1_ad)^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
  `fq:((A->bool)->lp1_lf)^2^2->complex`; `fs:(A->bool)->(lp1_lf)^2^2->complex`;
      `f':(lp1_ad)^2^2->complex`; `fq':((A->bool)->lp1_lf)^2^2->complex`];;

let CBDLP1_ZERO_CASE_TAC =
  MP_TAC(INST
   [`cbd_ktypes (k:A ring)`,
    `chis:((A->real)->complex^2^2->complex)->bool`]
   (SPEC_ALL CBDLP1_MEMBER_ZERO)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[STA_CONV_OP_FUN_ZERO; COMPLEX_MUL_RZERO];;

let LP_POWER_SUM_SPHERICAL_CLASS = prove
 (`!(k:A ring) (v:A->bool) n alpha beta s0 xc md lev s nt ea eb chi cht
    s1 f fa fq fs f' fq' w.
       number_field k /\
       prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
       is_slab_fundamental_domain k alpha beta s0 /\
       hecke_character k xc /\ has_modulus k xc md /\
       cbd_level k s lev /\ ~(v IN s) /\ v IN s1 /\
       cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
       is_unit_factorization k s1 f fa fq fs /\
       fs v IN cbd_local_spherical k v /\
       cbd_pure_test_fn k (cbd_ktypes k) lev s1 f' /\
       is_unit_factorization k s1 f' fa fq'
         (\q. if q = v
              then hecke_convolution (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (v:A->bool))):((lp1_lf)^2^2)group) (local_integral_set
                  (k:A ring) (v:A->bool)) complex_ring (fs v)
                  (cbd_hecke_power_sum k v n)
              else fs q) /\
       w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
       ==> conv_op k f' w =
           (\gx. satake_pow complex_ring n (ea v) (eb v) *
                 conv_op k f w gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `(ea:(A->bool)->complex) v`;
       `(eb:(A->bool)->complex) v`]
   LP_SPHERICAL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sig:((lp1_lf)^2^2->complex)->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "laws") (LABEL_TAC "cls"))) THEN
  USE_THEN "cls" (MP_TAC o SPECL (cbdlp1_class_vars @ [`cbd_hecke_power_sum
      (k:A ring) (v:A->bool) n`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ANN_POWER_SUM_SPHERICAL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(eb:(A->bool)->complex) v = Cx(&0)` THENL
   [CBDLP1_ZERO_CASE_TAC;
    USE_THEN "laws" (fun th -> FIRST_ASSUM(fun nz -> MP_TAC(MP th nz))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)])]);;


remove_type_abbrev "lp1_ad";;
remove_type_abbrev "lp1_lf";;
the_interface := cbd_lp_class_saved_interface;;
type_invention_error := cbd_lp_class_saved_tie;;

