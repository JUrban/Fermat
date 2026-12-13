(* ========================================================================= *)
(* THE ORDER V[j(q^q), j(q^(N q))] OF X_0(N q) OVER THE GAUSS RING OF        *)
(* X_0(N): THE BASE.                                                         *)
(*                                                                           *)
(* Let k0 be a field with a valuation ring v, residue field k of prime       *)
(* characteristic q through red: v -> k, and N prime to q. Write K, LL for   *)
(* the function fields of X_0(N), X_0(N q) over k0 (inside the Laurent       *)
(* series over k0, K inside LL by the first degeneracy map), V for the       *)
(* localized modular ring of level N (the Gauss valuation ring of K) with    *)
(* its reduction onto kap = the function field of X_0(N) over k, and         *)
(*                                                                           *)
(*   S = the ring generated in LL by V, j(q^q) and j(q^(N q)).               *)
(*                                                                           *)
(* The reduction rho of fractions of series with coefficients in v (the      *)
(* denominator of nonzero reduction) and rho o AL, AL the Atkin-Lehner       *)
(* involution of LL, are the two residue maps of S. This file has what the   *)
(* order theorem needs of them:                                              *)
(*                                                                           *)
(*  - rho on series over v, on V (there it is the reduction of level N) and  *)
(*    on the q-substitutions of V (the substitution of the reduction);       *)
(*  - V is a regular prolongation of v to K, so a valuation ring with        *)
(*    field of fractions K (X0NQ_ORDER_GAUSS_RING);                          *)
(*  - S lies in the fractions of series over v, and so does AL S; rho and    *)
(*    rho o AL are ring homomorphisms of S into kap (X0NQ_ORDER_RESIDUES);   *)
(*  - S is a finite V-algebra (j(q^(d q)) is a root of the modular equation  *)
(*    of level q over a ring with j(q^d)) that spans LL over K (LL is        *)
(*    generated over K by j(q^(N q)));                                       *)
(*  - the degrees: q + 1 for LL over K, and the q-substitution of kap is     *)
(*    finite, purely inseparable of degree q.                                *)
(*                                                                           *)
(* The theorems on V rest on the degree of the function field of X_0(N)      *)
(* over k(j) in characteristic q (FLT/modcurve_relfinrankpsi.ml), those      *)
(* on AL on the existence of an Atkin-Lehner automorphism                    *)
(* (FLT/modcurve_atkinlehnerexists.ml).                                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_order_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_degen_degrees.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modredlockernelinv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fmbasics.ml";;
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_x0model_gauss.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charpredinv.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_legs.ml";;
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_unif.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/xhchartalg.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr28.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/qexpresfield_gauss.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := true;;

let mg_x0model_order_base_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subring of a finite field extension l of k that contains an element x   *)
(* with l = k(x) spans l over k: its span contains the powers of x, and      *)
(* k[x] = k(x) for algebraic x.                                              *)
(* ------------------------------------------------------------------------- *)

let RING_SPANNING_SUBRING_SIMPLE_GENERATOR = prove
 (`!(h:A->B) k l s x.
        finite_extension (k,l) h /\ s subring_of l /\ x IN s /\
        subfield_generated l (x INSERT IMAGE h (ring_carrier k)) = l
        ==> ring_spanning (k,l) h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension (k,l) (h:A->B)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k)) = l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_spanning] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    RING_SIMPLE_EXTENSION_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN GEN_TAC THEN
  MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The modular equation of a prime level p inside a subfield of the series   *)
(* field: for a subset s of the subfield that contains j(q^d), the series    *)
(* j(q^(d p)) of the subfield is integral over the ring generated by s       *)
(* there (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL of                        *)
(* FLT/modcurve_mazurff.ml in the series field).                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_JQ_QEXPAND_MUL_PRIME_INTEGRAL = prove
 (`!(k:A ring) t s p d.
     field k /\ prime p /\ ~(d = 0) /\
     s SUBSET ring_carrier(subfield_generated (laurent_field k) t) /\
     laurent_qexpand k d (modular_jq k) IN s /\
     laurent_qexpand k (d * p) (modular_jq k) IN
     ring_carrier(subfield_generated (laurent_field k) t)
     ==> integral_element
          (subring_generated (subfield_generated (laurent_field k) t) s,
           subfield_generated (laurent_field k) t) I
          (laurent_qexpand k (d * p) (modular_jq k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SUBFIELD_GENERATED_INHERIT THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS
   `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)` THEN
  ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* ========================================================================= *)
(* 1. FRACTIONS OF SERIES WITH COEFFICIENTS IN v AND THEIR REDUCTION.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A series f with f s = r, where r and s have coefficients in v and the     *)
(* reduction of s is not 0, is such a fraction, and its reduction times the  *)
(* reduction of s is the reduction of r.                                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_RED_LOC_INTEGRAL_FRACTION = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) f r s.
        field k0 /\ field k /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        f IN ring_carrier(laurent_field k0) /\
        r IN laurent_integral_coeffs k0 v /\
        s IN laurent_integral_coeffs k0 v /\
        ~(laurent_coeffmap (k0,k) red s = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) f s = r
        ==> f IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) f IN
            ring_carrier(laurent_field k) /\
            ring_mul (laurent_field k)
              (laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) f)
              (laurent_coeffmap (k0,k) red s) =
            laurent_coeffmap (k0,k) red r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_integral_coeffs (k0:B ring) v subring_of laurent_field k0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f IN laurent_localized_at_ker (k0:B ring,k:A ring) red
           (laurent_integral_coeffs k0 v)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `laurent_integral_coeffs (k0:B ring) v`;
      `f:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_UNIQUE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SIMP_TAC[];
    MATCH_MP_TAC LAURENT_RED_LOC_SPEC THEN EXISTS_TAC `v:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* On the localized modular ring of level N the reduction of fractions is    *)
(* the reduction of that ring.                                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_RED_LOC_MODULAR_LOCALIZED = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N t.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0) /\
        t IN modular_localized (k0,k) v red N
        ==> t IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) t =
            modular_red_loc_hom (k0,k) v red N t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fk0" (el 0 ths) THEN LABEL_TAC "vsub" (el 1 ths) THEN
    LABEL_TAC "mi" (el 5 ths) THEN LABEL_TAC "wsub" (el 6 ths) THEN
    LABEL_TAC "hom" (el 8 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`)
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `t IN ring_carrier(laurent_field (k0:B ring)) /\
    r IN laurent_integral_coeffs k0 v /\
    s IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_INTEGRAL_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `laurent_integral_coeffs (k0:B ring) v`;
    `t:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_UNIQUE) THEN
  ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  MAP_EVERY EXISTS_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `laurent_field (k:A ring)`;
    `modular_localized (k0:B ring,k:A ring) v red N`;
    `modular_red_loc_hom (k0:B ring,k:A ring) v red N`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "fr" (MP_TAC o SPECL
   [`t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The substitution of q^d for q in an element t of the localized modular    *)
(* ring of level N is a fraction of series over v, and its reduction is the  *)
(* substitution in the reduction of t.                                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_RED_LOC_QEXPAND_MODULAR_LOCALIZED = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N d t.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0) /\
        ~(d = 0) /\ t IN modular_localized (k0,k) v red N
        ==> laurent_qexpand k0 d t IN
            laurent_localized_at_ker (k0,k) red
              (laurent_integral_coeffs k0 v) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
              (laurent_qexpand k0 d t) =
            laurent_qexpand k d (modular_red_loc_hom (k0,k) v red N t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fk0" (el 0 ths) THEN LABEL_TAC "vsub" (el 1 ths) THEN
    LABEL_TAC "fl0" (el 2 ths) THEN LABEL_TAC "fl" (el 3 ths) THEN
    LABEL_TAC "mi" (el 5 ths) THEN LABEL_TAC "wsub" (el 6 ths) THEN
    LABEL_TAC "hom" (el 8 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`)
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `t IN ring_carrier(laurent_field (k0:B ring)) /\
    r IN laurent_integral_coeffs k0 v /\
    s IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `r IN ring_carrier(laurent_field (k0:B ring)) /\
    s IN ring_carrier(laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`]
      LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
      (modular_red_loc_hom (k0,k) v red N t)
      (laurent_coeffmap (k0,k) red s) =
    laurent_coeffmap (k0:B ring,k:A ring) red r`
  ASSUME_TAC THENL
   [REMOVE_THEN "fr" (MP_TAC o SPECL
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN laurent_integral_coeffs (k0:B ring) v
        ==> laurent_coeffmap (k0,k:A ring) red x IN
            ring_carrier(laurent_field k)`
  (LABEL_TAC "cm") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `x:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `laurent_field (k:A ring)`;
    `modular_localized (k0:B ring,k:A ring) v red N`;
    `modular_red_loc_hom (k0:B ring,k:A ring) v red N`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rc" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 d t IN ring_carrier(laurent_field (k0:B ring)) /\
    laurent_qexpand k0 d r IN laurent_integral_coeffs k0 v /\
    laurent_qexpand k0 d s IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_QEXPAND_INTEGRAL_COEFFS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k0:B ring))
      (laurent_qexpand k0 d t) (laurent_qexpand k0 d s) =
    laurent_qexpand k0 d r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0:B ring,k:A ring) red (laurent_qexpand k0 d s) =
    laurent_qexpand k d (laurent_coeffmap (k0,k) red s) /\
    laurent_coeffmap (k0,k) red (laurent_qexpand k0 d r) =
    laurent_qexpand k d (laurent_coeffmap (k0,k) red r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_QEXPAND THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `laurent_qexpand (k0:B ring) d t`; `laurent_qexpand (k0:B ring) d r`;
    `laurent_qexpand (k0:B ring) d s`]
    LAURENT_RED_LOC_INTEGRAL_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO_IFF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `laurent_integral_coeffs (k0:B ring) v`;
    `laurent_qexpand (k0:B ring) d t`] LAURENT_RED_LOC_UNIQUE) THEN
  ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_qexpand (k0:B ring) d r`; `laurent_qexpand (k0:B ring) d s`] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO_IFF; LAURENT_QEXPAND;
               GSYM LAURENT_QEXPAND_MUL]);;

(* ------------------------------------------------------------------------- *)
(* For q not dividing N the series j(q^N) is not a q-substitution z(q^q):    *)
(* its order is -N, and the order of z(q^q) is q times that of z.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_JQ_QEXPAND_NOT_QEXPAND = prove
 (`!(k:A ring) q N z.
        field k /\ ~(q = 0) /\ ~(N = 0) /\ ~(q divides N) /\
        z IN ring_carrier(laurent_field k)
        ==> ~(laurent_qexpand k q z = laurent_qexpand k N (modular_jq k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~(laurent_qexpand k N (modular_jq k) = ring_0(laurent_field (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO_IFF]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `ring_0(laurent_field (k:A ring))`]
      LAURENT_QEXPAND_EQ_ZERO_IFF) THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD_QEXPAND) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `modular_jq (k:A ring)`]
    LAURENT_ORD_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(q divides N)` THEN
  REWRITE_TAC[num_divides; int_divides] THEN
  EXISTS_TAC `--(laurent_ord (k:A ring) z)` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ========================================================================= *)
(* 2. THE CONTEXT OF THE MODEL AND THE GAUSS RING OF LEVEL N.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What the context of the statements on the model of X_0(N q) gives: the    *)
(* homomorphism from the rationals, the valuation ring, the two function     *)
(* fields as fields generated in the series field.                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_CONTEXT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A).
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k
        ==> ring_homomorphism(rational_field,k0) hq /\
            valuation_subring k0 v /\ v subring_of k0 /\
            ~(q = 0) /\ ~(N * q = 0) /\
            field(laurent_field k0) /\ field(laurent_field k) /\
            modular_function_field_bar k0 hq N = x0_function_field k0 N /\
            modular_function_field_bar k0 hq (N * q) =
            x0_function_field k0 (N * q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_lies_over (k0:B ring) (v,m) q` THEN
    SIMP_TAC[valuation_lies_over];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_FIELD; MULT_EQ_0; modular_function_field_bar;
               MODULAR_BASE_CHANGE_X0_FULL_EQ_X0_FUNCTION_FIELD] THEN
  UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
  SIMP_TAC[valuation_subring]);;

(* ------------------------------------------------------------------------- *)
(* The localized modular ring of level N is a regular prolongation of v to   *)
(* the function field of X_0(N) over k0, with residue field the function     *)
(* field of X_0(N) over k: it is a valuation ring with that field of         *)
(* fractions and its reduction is onto, with kernel the nonunits.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_GAUSS_RING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k
        ==> regular_prolongation (k0,modular_function_field_bar k0 hq N)
              (laurent_const k0) v
              (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N) /\
            valuation_subring (modular_function_field_bar k0 hq N)
              (modular_localized (k0,k) v red N) /\
            modular_localized (k0,k) v red N subring_of
            modular_function_field_bar k0 hq N /\
            ring_carrier(subring_generated
              (modular_function_field_bar k0 hq N)
              (modular_localized (k0,k) v red N)) =
            modular_localized (k0,k) v red N /\
            valuation_ring(subring_generated
              (modular_function_field_bar k0 hq N)
              (modular_localized (k0,k) v red N)) /\
            field_of_fractions
             (subring_generated (modular_function_field_bar k0 hq N)
                (modular_localized (k0,k) v red N),
              modular_function_field_bar k0 hq N) I /\
            ring_homomorphism
             (subring_generated (modular_function_field_bar k0 hq N)
                (modular_localized (k0,k) v red N),
              x0_function_field k N)
             (modular_red_loc_hom (k0,k) v red N) /\
            IMAGE (modular_red_loc_hom (k0,k) v red N)
                  (modular_localized (k0,k) v red N) =
            ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> ((red:B->A) a = ring_0 k <=>
             a = ring_0 k0 \/ ~(ring_inv k0 a IN v))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_SURJECTIVE_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `mm:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`]
    RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
    `c:num->num->int`; `mm:num`] X0N_GAUSS_REGULAR_PROLONGATION) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[modular_function_field_bar;
               MODULAR_BASE_CHANGE_X0_FULL_EQ_X0_FUNCTION_FIELD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 2 ths) THEN
    ASSUME_TAC(el 3 ths)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_IMP_VALUATION_RING;
               VALUATION_SUBRING_FIELD_OF_FRACTIONS] THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red N subring_of
    x0_function_field k0 N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `valuation_subring (x0_function_field (k0:B ring) N)
        (modular_localized (k0,k:A ring) v red N)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ========================================================================= *)
(* 3. THE ORDER AND ITS TWO RESIDUE MAPS.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two function fields over k0: fields generated in the series field,    *)
(* the one of level N inside the one of level N q, which also contains the   *)
(* q-substitutions of the functions of level N.                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_LEVEL_FACTS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0)
        ==> modular_function_field_bar k0 hq N = x0_function_field k0 N /\
            modular_function_field_bar k0 hq (N * q) =
            x0_function_field k0 (N * q) /\
            field(modular_function_field_bar k0 hq N) /\
            field(modular_function_field_bar k0 hq (N * q)) /\
            ring_carrier(modular_function_field_bar k0 hq N) SUBSET
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ring_carrier(modular_function_field_bar k0 hq (N * q)) SUBSET
            ring_carrier(laurent_field k0) /\
            ring_carrier(modular_function_field_bar k0 hq (N * q)) subring_of
            laurent_field k0 /\
            modular_jq k0 IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            laurent_qexpand k0 N (modular_jq k0) IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> laurent_qexpand k0 q x IN
                     ring_carrier(modular_function_field_bar k0 hq (N * q))) /\
            (!h. h subring_of modular_function_field_bar k0 hq (N * q)
                 ==> h subring_of laurent_field k0) /\
            (!h. h subring_of laurent_field k0 /\
                 h SUBSET
                 ring_carrier(modular_function_field_bar k0 hq (N * q))
                 ==> h subring_of modular_function_field_bar k0 hq (N * q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(modular_function_field_bar (k0:B ring) hq N) SUBSET
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
         ==> laurent_qexpand k0 q x IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; modular_function_field_bar] THEN CONJ_TAC THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `x:((1->num)->B)#((1->num)->B)->bool`] HECKE_ALPHA_BAR_IN) THEN
      ASM_REWRITE_TAC[hecke_alpha_bar];
      MP_TAC(ISPECL
       [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `x:((1->num)->B)#((1->num)->B)->bool`] HECKE_BETA_BAR_IN) THEN
      ASM_REWRITE_TAC[hecke_beta_bar]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[modular_function_field_bar; MULT_EQ_0;
               MODULAR_BASE_CHANGE_X0_FULL_EQ_X0_FUNCTION_FIELD] THEN
  REWRITE_TAC[x0_function_field] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED;
               RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
               SUBFIELD_IMP_SUBRING_OF; SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of the field of level n m over l is a ring    *)
(* homomorphism of that field (it lies in its Galois group over l:           *)
(* BASE_CHANGE_AUT_IN_GALOIS_GROUP of FLT/modcurve_basechangegal.ml;         *)
(* the statement with the Galois group is ATKIN_LEHNER_BAR_IN_GALOIS_GROUP   *)
(* of FLT/drlevelgeomautplace.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_BAR_RING_HOMOMORPHISM = prove
 (`!(l:B ring) (h:real->B) n m.
        field l /\ ring_homomorphism(rational_field,l) h
        ==> ring_homomorphism
             (modular_function_field_bar l h (n * m),
              modular_function_field_bar l h (n * m))
             (atkin_lehner_bar l h n m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `x0_function_field_full rational_field (n * m)`;
    `atkin_lehner_involution_full n m`] BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[GSYM ATKIN_LEHNER_BAR; GSYM modular_function_field_bar] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    REWRITE_TAC[x0_function_field_full;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                ATKIN_LEHNER_INVOLUTION_FULL] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    REWRITE_TAC[ring_endomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* The values of the two residue maps. (A) For a series f of level N with    *)
(* coefficients in v: f(q^q) lies in the field of level N q, the Atkin-      *)
(* Lehner involution takes it to f, and both are reduced coefficientwise.    *)
(* (B) For t in the localized ring of level N: the involution takes t to     *)
(* t(q^q), the reduction of t is that of level N and the reduction of        *)
(* t(q^q) is its q-substitution.                                             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_RESIDUE_VALUES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> (!f. f IN laurent_integral_coeffs k0 v /\
                 f IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> laurent_qexpand k0 q f IN
                     ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                     laurent_qexpand k0 q f IN
                     laurent_localized_at_ker (k0,k) red
                       (laurent_integral_coeffs k0 v) /\
                     atkin_lehner_bar k0 hq N q (laurent_qexpand k0 q f) =
                     f /\
                     f IN laurent_localized_at_ker (k0,k) red
                            (laurent_integral_coeffs k0 v) /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       (laurent_qexpand k0 q f) =
                     laurent_qexpand k q (laurent_coeffmap (k0,k) red f) /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       f =
                     laurent_coeffmap (k0,k) red f) /\
            (!t. t IN modular_localized (k0,k) v red N
                 ==> t IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     t IN laurent_localized_at_ker (k0,k) red
                            (laurent_integral_coeffs k0 v) /\
                     atkin_lehner_bar k0 hq N q t = laurent_qexpand k0 q t /\
                     laurent_qexpand k0 q t IN
                     ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                     laurent_qexpand k0 q t IN
                     laurent_localized_at_ker (k0,k) red
                       (laurent_integral_coeffs k0 v) /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       t =
                     modular_red_loc_hom (k0,k) v red N t /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       (laurent_qexpand k0 q t) =
                     laurent_qexpand k q
                       (modular_red_loc_hom (k0,k) v red N t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "beta" (el 9 ths) THEN
    SUBGOAL_THEN
     `modular_localized (k0:B ring,k:A ring) v red N SUBSET
      ring_carrier(modular_function_field_bar k0 hq N)`
    (LABEL_TAC "vk") THENL
     [SUBST1_TAC(el 0 ths) THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
       X0N_GAUSS_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o el 7 o CONJUNCTS);
      ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `f:((1->num)->B)#((1->num)->B)->bool`] X0NQ_ATKIN_LEHNER_LEGS) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `laurent_qexpand k0 q f IN laurent_integral_coeffs (k0:B ring) v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `laurent_integral_coeffs (k0:B ring) v`;
      `f:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_EQ_COEFFMAP) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `laurent_integral_coeffs (k0:B ring) v`;
      `laurent_qexpand (k0:B ring) q f`] LAURENT_RED_LOC_EQ_COEFFMAP) THEN
    ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_QEXPAND THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `t IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)`
    ASSUME_TAC THENL
     [USE_THEN "vk" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `t:((1->num)->B)#((1->num)->B)->bool`] X0NQ_ATKIN_LEHNER_LEGS) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
      `t:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_RED_LOC_MODULAR_LOCALIZED) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`; `q:num`;
      `t:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_RED_LOC_QEXPAND_MODULAR_LOCALIZED) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The generators of the order: j(q^q), j(q^(N q)) and the localized ring    *)
(* of level N. Each of them and its image under the Atkin-Lehner involution  *)
(* is a fraction of series over v in the field of level N q, with reduction  *)
(* in the function field of X_0(N) over k.                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_GENERATORS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        x IN {laurent_qexpand k0 q (modular_jq k0),
              laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
             UNION modular_localized (k0,k) v red N
        ==> x IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            x IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            atkin_lehner_bar k0 hq N q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q x IN
            laurent_localized_at_ker (k0,k) red
              (laurent_integral_coeffs k0 v) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) x IN
            ring_carrier(x0_function_field k N) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
              (atkin_lehner_bar k0 hq N q x) IN
            ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k IN ring_carrier(x0_function_field (k:A ring) N) /\
    laurent_qexpand k N (modular_jq k) IN
    ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field (k:A ring) N)
        ==> laurent_qexpand k q z IN ring_carrier(x0_function_field k N)`
  (LABEL_TAC "twc") THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
      X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "mi" (el 5 ths) THEN LABEL_TAC "rk" (el 9 ths)) THEN
  SUBGOAL_THEN
   `modular_jq k0 IN modular_ring (k0:B ring) v N /\
    laurent_qexpand k0 N (modular_jq k0) IN modular_ring k0 v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k0 IN laurent_integral_coeffs (k0:B ring) v /\
    laurent_qexpand k0 N (modular_jq k0) IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mi" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "subp" (REWRITE_RULE[SUBSET] (el 4 ths)) THEN
    ASSUME_TAC(el 7 ths) THEN ASSUME_TAC(el 8 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`] X0NQ_ORDER_RESIDUE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vb")) THEN
  UNDISCH_TAC
   `x IN {laurent_qexpand k0 q (modular_jq k0),
          laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
         UNION modular_localized (k0:B ring,k:A ring) v red N` THEN
  REWRITE_TAC[IN_UNION; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REMOVE_THEN "va" (MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM SUBST1_TAC THEN
    REMOVE_THEN "va" (MP_TAC o SPEC
     `laurent_qexpand k0 N (modular_jq (k0:B ring))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REMOVE_THEN "vb" (MP_TAC o SPEC
     `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for every element of the order: the fractions of series over v   *)
(* in the field of level N q with reduction in the function field over k     *)
(* form a subring of that field, and so does its preimage under the          *)
(* Atkin-Lehner involution; both contain the generators.                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_MEMBER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) s.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        s IN ring_carrier(subring_generated
               (modular_function_field_bar k0 hq (N * q))
               ({laurent_qexpand k0 q (modular_jq k0),
                 laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
                UNION modular_localized (k0,k) v red N))
        ==> s IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            s IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            atkin_lehner_bar k0 hq N q s IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q s IN
            laurent_localized_at_ker (k0,k) red
              (laurent_integral_coeffs k0 v) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) s IN
            ring_carrier(x0_function_field k N) /\
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
              (atkin_lehner_bar k0 hq N q s) IN
            ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the ring of the fractions and its reduction *)
  SUBGOAL_THEN
   `laurent_localized_at_ker (k0:B ring,k:A ring) red
      (laurent_integral_coeffs k0 v) subring_of laurent_field k0 /\
    ring_homomorphism
     (subring_generated (laurent_field k0)
        (laurent_localized_at_ker (k0,k) red (laurent_integral_coeffs k0 v)),
      laurent_field k)
     (laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fisub") (LABEL_TAC "rhohom")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING;
      MATCH_MP_TAC LAURENT_RED_LOC_HOMOMORPHISM] THEN
    EXISTS_TAC `v:B->bool` THEN
    ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) N) subring_of laurent_field k`
  (LABEL_TAC "kssub") THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the involution is a ring homomorphism of the field of level N q *)
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (atkin_lehner_bar k0 hq N q)`
  (LABEL_TAC "alhom") THENL
   [MATCH_MP_TAC ATKIN_LEHNER_BAR_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "llsub" (el 6 ths) THEN
    SUBGOAL_THEN
     `!h. h subring_of laurent_field (k0:B ring) /\
          h SUBSET ring_carrier(modular_function_field_bar k0 hq (N * q))
          ==> h subring_of modular_function_field_bar k0 hq (N * q)`
    (LABEL_TAC "tosub") THENL
     [SUBST1_TAC(el 1 ths) THEN
      REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ];
      ALL_TAC]) THEN
  (* the two subrings *)
  USE_THEN "rhohom" (fun rh -> USE_THEN "kssub" (fun kb ->
    LABEL_TAC "a1" (CONJUNCT1(GEN_REWRITE_RULE I
     [SUBRING_OF_SUBRING_GENERATED_EQ]
     (MATCH_MP SUBRING_OF_HOMOMORPHIC_PREIMAGE (CONJ rh kb)))))) THEN
  USE_THEN "a1" (fun a -> USE_THEN "llsub" (fun b ->
    USE_THEN "tosub" (fun ts ->
      let th = MATCH_MP SUBRING_OF_INTER (CONJ a b) in
      let st = rand(rator(concl th)) in
      LABEL_TAC "a2" (MATCH_MP ts (CONJ th
       (ISPECL [rand st; rand(rator st)] (CONJUNCT2 INTER_SUBSET))))))) THEN
  USE_THEN "alhom" (fun ah -> USE_THEN "a2" (fun a ->
    LABEL_TAC "a3"
     (MATCH_MP SUBRING_OF_HOMOMORPHIC_PREIMAGE (CONJ ah a)))) THEN
  (* both contain the generators, hence the order *)
  MP_TAC(GEN `x:((1->num)->B)#((1->num)->B)->bool` (ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `x:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_ORDER_GENERATORS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gen") THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field (k0:B ring))
      (laurent_localized_at_ker (k0,k:A ring) red
        (laurent_integral_coeffs k0 v))) =
    laurent_localized_at_ker (k0,k) red (laurent_integral_coeffs k0 v)`
  (LABEL_TAC "fic") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  (let g0 =
    `{laurent_qexpand k0 q (modular_jq k0),
      laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
     UNION modular_localized (k0:B ring,k:A ring) v red N`
   and minimal = REWRITE_RULE[IMP_CONJ_ALT] SUBRING_GENERATED_MINIMAL in
   USE_THEN "a2" (MP_TAC o SPEC g0 o MATCH_MP minimal) THEN
   USE_THEN "a3" (MP_TAC o SPEC g0 o MATCH_MP minimal)) THEN
  USE_THEN "fic" (fun th ->
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; th]) THEN
  USE_THEN "gen" (fun th -> SIMP_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two residue maps of the order: the reduction of fractions and its     *)
(* composition with the Atkin-Lehner involution are ring homomorphisms of    *)
(* the order into the function field of X_0(N) over k.                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_RESIDUES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> ring_homomorphism
             (subring_generated (modular_function_field_bar k0 hq (N * q))
               (ring_carrier(subring_generated
                 (modular_function_field_bar k0 hq (N * q))
                 ({laurent_qexpand k0 q (modular_jq k0),
                   laurent_qexpand k0 q
                    (laurent_qexpand k0 N (modular_jq k0))}
                  UNION modular_localized (k0,k) v red N))),
              x0_function_field k N)
             (laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)) /\
            ring_homomorphism
             (subring_generated (modular_function_field_bar k0 hq (N * q))
               (ring_carrier(subring_generated
                 (modular_function_field_bar k0 hq (N * q))
                 ({laurent_qexpand k0 q (modular_jq k0),
                   laurent_qexpand k0 q
                    (laurent_qexpand k0 N (modular_jq k0))}
                  UNION modular_localized (k0,k) v red N))),
              x0_function_field k N)
             (laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) o
              atkin_lehner_bar k0 hq N q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  (* the six memberships *)
  MP_TAC(GEN `s:((1->num)->B)#((1->num)->B)->bool` (ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `s:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_ORDER_MEMBER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mem") THEN
  (* the rules of the reduction on the fractions *)
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `laurent_field (k:A ring)`;
    `laurent_localized_at_ker (k0:B ring,k:A ring) red
       (laurent_integral_coeffs k0 v)`;
    `laurent_red_loc (k0:B ring,k:A ring) red
       (laurent_integral_coeffs k0 v)`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING;
      MATCH_MP_TAC LAURENT_RED_LOC_HOMOMORPHISM] THEN
    EXISTS_TAC `v:B->bool` THEN
    ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING];
    STRIP_TAC] THEN
  (* the operations of the two fields are those of the series fields *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_0 (modular_function_field_bar (k0:B ring) hq (N * q)) =
      ring_0 (laurent_field k0) /\
      ring_1 (modular_function_field_bar k0 hq (N * q)) =
      ring_1 (laurent_field k0) /\
      ring_neg (modular_function_field_bar k0 hq (N * q)) =
      ring_neg (laurent_field k0) /\
      ring_add (modular_function_field_bar k0 hq (N * q)) =
      ring_add (laurent_field k0) /\
      ring_mul (modular_function_field_bar k0 hq (N * q)) =
      ring_mul (laurent_field k0)`
    STRIP_ASSUME_TAC THENL
     [SUBST1_TAC(el 1 (CONJUNCTS th)) THEN
      REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `ring_0 (x0_function_field (k:A ring) N) = ring_0 (laurent_field k) /\
    ring_1 (x0_function_field k N) = ring_1 (laurent_field k) /\
    ring_neg (x0_function_field k N) = ring_neg (laurent_field k) /\
    ring_add (x0_function_field k N) = ring_add (laurent_field k) /\
    ring_mul (x0_function_field k N) = ring_mul (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* the rules of the involution *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    ATKIN_LEHNER_BAR_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED; SUBSET;
              FORALL_IN_IMAGE; o_THM] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 4. THE ORDER IS FINITE OVER THE GAUSS RING AND SPANS; THE DEGREES.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The order is a finite algebra over the localized ring of level N: it is   *)
(* generated over it by j(q^q) and j(q^(N q)), roots of the modular          *)
(* equation of level q over rings that contain j(q) and j(q^N).              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_FINITE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> finite_algebra
             (subring_generated (modular_function_field_bar k0 hq N)
                (modular_localized (k0,k) v red N),
              subring_generated (modular_function_field_bar k0 hq (N * q))
               (ring_carrier(subring_generated
                 (modular_function_field_bar k0 hq (N * q))
                 ({laurent_qexpand k0 q (modular_jq k0),
                   laurent_qexpand k0 q
                    (laurent_qexpand k0 N (modular_jq k0))}
                  UNION modular_localized (k0,k) v red N))))
             (hecke_alpha_bar k0 N q o I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `hecke_alpha_bar (k0:B ring) N q o I = I` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hecke_alpha_bar (k0:B ring) N q = I` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; I_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths] THEN
    MAP_EVERY (ASSUME_TAC o REWRITE_RULE[el 0 ths; el 1 ths])
     [el 4 ths; el 7 ths; el 8 ths; el 9 ths]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "wsub" (el 6 ths) THEN LABEL_TAC "wk" (el 7 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "mr" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `modular_jq k0 IN modular_localized (k0:B ring,k:A ring) v red N /\
    laurent_qexpand k0 N (modular_jq k0) IN modular_localized (k0,k) v red N`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!r. r IN modular_ring (k0:B ring) v N
          ==> r IN modular_localized (k0,k:A ring) v red N`
    ASSUME_TAC THENL
     [USE_THEN "mr" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[MODULAR_RING] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red N SUBSET
    ring_carrier(x0_function_field k0 (N * q))`
  (LABEL_TAC "wl") THENL
   [TRANS_TAC SUBSET_TRANS `ring_carrier(x0_function_field (k0:B ring) N)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (x0_function_field (k0:B ring) N)
      (modular_localized (k0,k:A ring) v red N) =
    subring_generated (laurent_field k0) (modular_localized (k0,k) v red N) /\
    subring_generated (x0_function_field k0 (N * q))
      (modular_localized (k0,k) v red N) =
    subring_generated (laurent_field k0) (modular_localized (k0,k) v red N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "veqk") (LABEL_TAC "veql")) THENL
   [REWRITE_TAC[x0_function_field] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBFIELD_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[GSYM x0_function_field];
    ALL_TAC] THEN
  USE_THEN "veqk" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field (k0:B ring))
       (modular_localized (k0,k:A ring) v red N)`;
    `x0_function_field (k0:B ring) (N * q)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `{laurent_qexpand k0 q (modular_jq (k0:B ring)),
      laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  USE_THEN "wsub" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th; IMAGE_I]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "veqk" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    USE_THEN "veql" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k0:B ring`;
      `IMAGE (laurent_const k0) (ring_carrier k0) UNION
       {modular_jq (k0:B ring), laurent_qexpand k0 (N * q) (modular_jq k0)}`;
      `modular_localized (k0:B ring,k:A ring) v red N`; `q:num`; `1`]
      MODULAR_JQ_QEXPAND_MUL_PRIME_INTEGRAL) THEN
    REWRITE_TAC[GSYM x0_function_field; MULT_CLAUSES; ARITH_EQ] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ];
    USE_THEN "veql" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k0:B ring`;
      `IMAGE (laurent_const k0) (ring_carrier k0) UNION
       {modular_jq (k0:B ring), laurent_qexpand k0 (N * q) (modular_jq k0)}`;
      `modular_localized (k0:B ring,k:A ring) v red N`; `q:num`; `N:num`]
      MODULAR_JQ_QEXPAND_MUL_PRIME_INTEGRAL) THEN
    REWRITE_TAC[GSYM x0_function_field] THEN
    SUBGOAL_THEN
     `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring)) =
      laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [MULT_SYM] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN
      ASM_SIMP_TAC[MODULAR_JQ];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The order spans the field of level N q over the field of level N: it      *)
(* contains j(q^(N q)), which generates the larger field over the smaller.   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_SPANNING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0)
        ==> ring_spanning
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_alpha_bar k0 N q)
             (ring_carrier(subring_generated
               (modular_function_field_bar k0 hq (N * q))
               ({laurent_qexpand k0 q (modular_jq k0),
                 laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
                UNION modular_localized (k0,k) v red N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hecke_alpha_bar (k0:B ring) N q = I` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; I_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths] THEN
    MAP_EVERY (ASSUME_TAC o REWRITE_RULE[el 0 ths; el 1 ths])
     [el 4 ths; el 7 ths; el 8 ths; el 9 ths]) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RING_SPANNING_SUBRING_SIMPLE_GENERATOR THEN
  EXISTS_TAC
   `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq (k0:B ring)))` THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED; IMAGE_I] THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) IN
    ring_carrier(x0_function_field (k0:B ring) (N * q))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) =
    laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`
  SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [MULT_SYM] THEN
    MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN ASM_SIMP_TAC[MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
     ring_carrier(x0_function_field (k0:B ring) N)) SUBSET
    ring_carrier(x0_function_field k0 (N * q)) /\
    (IMAGE (laurent_const k0) (ring_carrier k0) UNION
     {modular_jq k0, laurent_qexpand k0 (N * q) (modular_jq k0)}) SUBSET
    (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
     ring_carrier(x0_function_field k0 N))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                NOT_IN_EMPTY; IN_INSERT] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SPEC_TAC
   (`laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
     ring_carrier(x0_function_field (k0:B ring) N)`,
    `t0:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  GEN_TAC THEN REWRITE_TAC[x0_function_field] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS
   `t0:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
  TRANS_TAC SUBSET_TRANS
   `ring_carrier(subfield_generated (laurent_field (k0:B ring))
     (IMAGE (laurent_const k0) (ring_carrier k0) UNION
      {modular_jq k0, laurent_qexpand k0 (N * q) (modular_jq k0)}))` THEN
  ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The degrees: the q-substitution of the function field of X_0(N) over k    *)
(* is finite and purely inseparable of degree q, and the field of level N q  *)
(* has degree 1 + q over that of level N.                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_DEGREES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ algebraically_closed_field k /\
        ring_char k = q
        ==> finite_extension
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) /\
            purely_inseparable_extension
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) /\
            extension_degree
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q) = q /\
            extension_degree
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_alpha_bar k0 N q) = 1 + q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_QEXPAND_PURELY_INSEPARABLE;
               FINRANK_ALONG_HECKE_ALPHA_BAR] THEN
  ARITH_TAC);;

(* ========================================================================= *)
(* 5. THE VALUES OF THE RESIDUE MAPS ON THE GENERATORS; A SUBFIELD CRITERION.*)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The generators lie in the order; the first residue map takes j(q^q),      *)
(* j(q^(N q)) and t to the q-substitutions of j, of j(q^N) and to the        *)
(* reduction of t, the second to j, j(q^N) and the q-substitution of the     *)
(* reduction of t.                                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORDER_GENERATOR_VALUES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> (laurent_qexpand k0 q (modular_jq k0) IN
             ring_carrier(subring_generated
               (modular_function_field_bar k0 hq (N * q))
               ({laurent_qexpand k0 q (modular_jq k0),
                 laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
                UNION modular_localized (k0,k) v red N)) /\
             laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
               (laurent_qexpand k0 q (modular_jq k0)) =
             laurent_qexpand k q (modular_jq k) /\
             laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
               (atkin_lehner_bar k0 hq N q
                 (laurent_qexpand k0 q (modular_jq k0))) =
             modular_jq k) /\
            (laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) IN
             ring_carrier(subring_generated
               (modular_function_field_bar k0 hq (N * q))
               ({laurent_qexpand k0 q (modular_jq k0),
                 laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
                UNION modular_localized (k0,k) v red N)) /\
             laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
               (laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))) =
             laurent_qexpand k q (laurent_qexpand k N (modular_jq k)) /\
             laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
               (atkin_lehner_bar k0 hq N q
                 (laurent_qexpand k0 q
                   (laurent_qexpand k0 N (modular_jq k0)))) =
             laurent_qexpand k N (modular_jq k)) /\
            (!t. t IN modular_localized (k0,k) v red N
                 ==> t IN
                     ring_carrier(subring_generated
                       (modular_function_field_bar k0 hq (N * q))
                       ({laurent_qexpand k0 q (modular_jq k0),
                         laurent_qexpand k0 q
                          (laurent_qexpand k0 N (modular_jq k0))}
                        UNION modular_localized (k0,k) v red N)) /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       t =
                     modular_red_loc_hom (k0,k) v red N t /\
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       (atkin_lehner_bar k0 hq N q t) =
                     laurent_qexpand k q
                       (modular_red_loc_hom (k0,k) v red N t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mi" o el 5 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `modular_jq k0 IN modular_ring (k0:B ring) v N /\
    laurent_qexpand k0 N (modular_jq k0) IN modular_ring k0 v N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k0 IN laurent_integral_coeffs (k0:B ring) v /\
    laurent_qexpand k0 N (modular_jq k0) IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mi" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "subp" (REWRITE_RULE[SUBSET] (el 4 ths)) THEN
    ASSUME_TAC(el 7 ths) THEN ASSUME_TAC(el 8 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`] X0NQ_ORDER_RESIDUE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vb")) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "va" (MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "va" (MP_TAC o SPEC
     `laurent_qexpand k0 N (modular_jq (k0:B ring))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "vb" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[IN_UNION]);;

(* ------------------------------------------------------------------------- *)
(* A subfield of the function field of X_0(N) that contains the constants,   *)
(* j and j(q^N) is the whole field.                                          *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_SUBSET_SUBFIELD = prove
 (`!(k:A ring) N c.
        c subfield_of x0_function_field k N /\
        (!a. a IN ring_carrier k ==> laurent_const k a IN c) /\
        modular_jq k IN c /\ laurent_qexpand k N (modular_jq k) IN c
        ==> ring_carrier(x0_function_field k N) SUBSET c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x0_function_field; SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                  NOT_IN_EMPTY]);;

the_interface := mg_x0model_order_base_saved_interface;;
type_invention_error := mg_x0model_order_base_saved_tie;;
