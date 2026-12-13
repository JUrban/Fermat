(* ========================================================================= *)
(* THE ORDER V1[j(q^(N q))] OF X_0(N q) OVER THE GAUSS RING OF THE j-LINE    *)
(* AND THE COMMON INTEGERS OF THE TWO GAUSS PROLONGATIONS.                   *)
(*                                                                           *)
(* Let k0 be an algebraic closure of the rationals with a valuation ring v   *)
(* over a prime q, residue field k through red: v -> k (onto, k              *)
(* algebraically closed), and N prime to q. Write LL for the function field  *)
(* of X_0(N q) over k0 (inside the Laurent series over k0), kap for the      *)
(* function field of X_0(N) over k, V1 for the localized modular ring of     *)
(* level 1 (the Gauss valuation ring of k0(j), with its reduction onto       *)
(* k(j)), and                                                                *)
(*                                                                           *)
(*   T = the ring generated in LL by V1 and x = j(q^(N q)).                  *)
(*                                                                           *)
(* Let (w1,r1) be a Gauss prolongation of v to LL: a regular prolongation    *)
(* with residue field kap whose ring is the set of the fractions of series   *)
(* with coefficients in v (the reduction of the denominator not 0) and       *)
(* whose residue map reduces the coefficients of such series; and (w2,r2)    *)
(* its transform under the Atkin-Lehner involution AL of LL. Then            *)
(*                                                                           *)
(*   X0NQ_GAUSS_ORDER:   w1 INTER w2 = T (its last clause).                  *)
(*                                                                           *)
(* The proof is the content lemma SUBALGEBRA_EQ_COMMON_INTEGERS of           *)
(* FLT/mg_subalgebra_twobranch.ml over the valuation ring V1:                *)
(*  - T is finite over V1 (x is a root of the modular equation of level      *)
(*    N q, monic over Z[j]) and spans LL over k0(j);                         *)
(*  - r1 and r2 restrict to T; on V1 they are the reduction of level 1 and   *)
(*    its q-substitution (AL is the q-substitution on the functions of       *)
(*    level N), and r1 x = j(q^(N q)), r2 x = j(q^N) over k;                 *)
(*  - the two legs: kap over k(j) through the inclusion (degree psi(N)) and  *)
(*    through the q-substitution tw of kap (degree q psi(N)); the sum is     *)
(*    psi(N q), the degree of LL over k0(j);                                 *)
(*  - (r1,r2) maps T onto kap x kap: the images of T are subfields of kap    *)
(*    (kap is algebraic over both legs) that contain tw(kap) and j, resp.    *)
(*    j(q^N), which are not q-substitutions (Laurent orders -1 and -N), and  *)
(*    tw has prime degree q: so both images are kap; e1 = t0^q - j and       *)
(*    e2 = t1^q - x, with r2 t0 = j and r1 t1 = j(q^N), separate the two     *)
(*    residue maps.                                                          *)
(*                                                                           *)
(* The theorems rest on the degree of the function field of X_0(N) over      *)
(* k(j) in characteristic q, on the existence of an Atkin-Lehner             *)
(* automorphism of the full function field, and on the degree psi(N q) of    *)
(* the function field of X_0(N q) over k0(j). The existence of a Gauss       *)
(* prolongation is not used here: (w1,r1) is given by its three properties.  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_gaussorder_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_order_base.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0bar_degree_over_j.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/finitefreemodule.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_subalgebra_twobranch.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := true;;

let mg_x0model_gaussorder_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A field extension of prime degree has no proper intermediate field: a     *)
(* subfield of l that contains the image of k and one more element is l.     *)
(* ------------------------------------------------------------------------- *)

let FIELD_EXTENSION_PRIME_DEGREE_INTERMEDIATE = prove
 (`!(h:A->B) k l s.
        field_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
        ~(s SUBSET IMAGE h (ring_carrier k))
        ==> s = ring_carrier l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated l (s:B->bool)) = s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (subfield_generated l s,l) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,subfield_generated l s) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_INTERMEDIATE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `I:B->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
    `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_MUL_EQ_ONE) THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`]
      EXTENSION_DEGREE_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (s:B->bool)`; `l:B ring`]
      EXTENSION_DEGREE_EQ_1) THEN
    ASM_REWRITE_TAC[IMAGE_I]]);;

(* ------------------------------------------------------------------------- *)
(* A subring of an algebraic field extension that contains the image of the  *)
(* base field is a subfield.                                                 *)
(* ------------------------------------------------------------------------- *)

let SUBRING_OF_ALGEBRAIC_EXTENSION_IMP_SUBFIELD = prove
 (`!(h:A->B) k l s.
        algebraic_extension (k,l) h /\ s subring_of l /\
        IMAGE h (ring_carrier k) SUBSET s
        ==> s subfield_of l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[algebraic_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_inv l (x:B) IN
    ring_carrier
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN ASM SET_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* A leg of a residue field: for a ring homomorphism red of r onto a field   *)
(* kap0 and a finite extension g of kap0, the kernel of red is a maximal     *)
(* ideal and g composed with the map of the quotient induced by red is a     *)
(* finite extension of the same degree.                                      *)
(* ------------------------------------------------------------------------- *)

let RING_EPIMORPHISM_RESIDUE_LEG = prove
 (`!(r:A ring) (kap0:D ring) (kap:E ring) red (gg:D->E).
        field kap0 /\ ring_epimorphism (r,kap0) red /\
        finite_extension (kap0,kap) gg
        ==> maximal_ideal r (ring_kernel (r,kap0) red) /\
            (!a. a IN ring_carrier r
                 ==> (gg o ring_quotient_lift r (ring_kernel (r,kap0) red) red)
                       (ring_coset r (ring_kernel (r,kap0) red) a) =
                     gg(red a)) /\
            finite_extension
             (quotient_ring r (ring_kernel (r,kap0) red),kap)
             (gg o ring_quotient_lift r (ring_kernel (r,kap0) red) red) /\
            extension_degree
             (quotient_ring r (ring_kernel (r,kap0) red),kap)
             (gg o ring_quotient_lift r (ring_kernel (r,kap0) red) red) =
            extension_degree (kap0,kap) gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `kap0:D ring`; `red:A->D`]
    RING_ISOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `kap0:D ring`; `red:A->D`]
    MAXIMAL_IDEAL_EPIMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `finite_extension
     (quotient_ring r (ring_kernel (r,kap0) red),kap0)
     (ring_quotient_lift r (ring_kernel (r,kap0) red) (red:A->D)) /\
    extension_degree
     (quotient_ring r (ring_kernel (r,kap0) red),kap0)
     (ring_quotient_lift r (ring_kernel (r,kap0) red) (red:A->D)) = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM;
      MATCH_MP_TAC EXTENSION_DEGREE_ISOMORPHISM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `kap0:D ring` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`ring_quotient_lift r (ring_kernel (r,kap0) red) (red:A->D)`;
      `gg:D->E`; `quotient_ring r (ring_kernel (r:A ring,kap0:D ring) red)`;
      `kap0:D ring`; `kap:E ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; MULT_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The function field of level 1 is the field k(j) of the j-line.            *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_ONE_INSERT = prove
 (`!k:A ring.
        field k
        ==> x0_function_field k 1 =
            subfield_generated (laurent_field k)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The field of the j-line inside the function field of X_0(n), both as      *)
(* fields generated in the series field.                                     *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_LEVEL_ONE_FACTS = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> field(laurent_field k) /\
            field(x0_function_field k 1) /\ field(x0_function_field k n) /\
            ring_carrier(x0_function_field k 1) SUBSET
            ring_carrier(x0_function_field k n) /\
            ring_carrier(x0_function_field k n) SUBSET
            ring_carrier(laurent_field k) /\
            field_extension (x0_function_field k 1,x0_function_field k n) I /\
            modular_jq k IN ring_carrier(x0_function_field k 1) /\
            (!a. a IN ring_carrier k
                 ==> laurent_const k a IN
                     ring_carrier(x0_function_field k 1)) /\
            laurent_qexpand k n (modular_jq k) IN
            ring_carrier(x0_function_field k n) /\
            subfield_generated (x0_function_field k n)
             (laurent_qexpand k n (modular_jq k) INSERT
              ring_carrier(x0_function_field k 1)) =
            x0_function_field k n /\
            subfield_generated (x0_function_field k n)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)) =
            x0_function_field k 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!d. ~(d = 0)
        ==> (IMAGE (laurent_const k) (ring_carrier k) UNION
             {modular_jq k, laurent_qexpand k d (modular_jq (k:A ring))})
            SUBSET ring_carrier(laurent_field k)`
  (LABEL_TAC "gen") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0)
        ==> (!a. a IN ring_carrier k
                 ==> laurent_const k a IN
                     ring_carrier(x0_function_field (k:A ring) d)) /\
            modular_jq k IN ring_carrier(x0_function_field k d) /\
            laurent_qexpand k d (modular_jq k) IN
            ring_carrier(x0_function_field k d)`
  (LABEL_TAC "mem") THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[x0_function_field] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[IN_UNION; IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) n) subfield_of
    laurent_field k /\
    ring_carrier(x0_function_field k n) SUBSET ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)) SUBSET
    ring_carrier(x0_function_field (k:A ring) n)`
  (LABEL_TAC "jc") THENL
   [USE_THEN "mem" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) 1) SUBSET
    ring_carrier(x0_function_field k n)`
  (LABEL_TAC "sub") THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE_INSERT] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k n (modular_jq (k:A ring)) IN
    ring_carrier(x0_function_field k n)`
  (LABEL_TAC "xin") THENL
   [USE_THEN "mem" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x0_function_field] THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    REWRITE_TAC[x0_function_field] THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k 1 (modular_jq k)}`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k n (modular_jq k)}`]
      FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[];
    USE_THEN "mem" (MP_TAC o SPEC `1`) THEN SIMP_TAC[ARITH_EQ];
    USE_THEN "mem" (MP_TAC o SPEC `1`) THEN SIMP_TAC[ARITH_EQ];
    FIRST_ASSUM ACCEPT_TAC;
    ABBREV_TAC
     `u = laurent_qexpand k n (modular_jq (k:A ring)) INSERT
          ring_carrier(x0_function_field k 1)` THEN
    SUBGOAL_THEN
     `(u:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET
      ring_carrier(x0_function_field k n) /\
      laurent_qexpand k n (modular_jq (k:A ring)) IN u /\
      modular_jq k IN u /\
      (!a. a IN ring_carrier k ==> laurent_const k a IN u)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN
      USE_THEN "mem" (MP_TAC o SPEC `1`) THEN USE_THEN "xin" MP_TAC THEN
      USE_THEN "sub" MP_TAC THEN SIMP_TAC[ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET
      ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(x0_function_field (k:A ring) n)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [x0_function_field] THEN
    TRANS_TAC EQ_TRANS `subfield_generated (laurent_field (k:A ring)) u` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_REWRITE_TAC[GSYM x0_function_field];
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
      ASM_REWRITE_TAC[GSYM x0_function_field] THEN
      REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE_INSERT] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[GSYM x0_function_field]]);;

(* ========================================================================= *)
(* 1. THE GAUSS RING OF THE j-LINE AND THE ATKIN-LEHNER INVOLUTION.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The localized modular ring of level 1 is a valuation ring of k0(j) and    *)
(* its reduction maps it onto k(j) (X0N_GAUSS_REGULAR_PROLONGATION at level  *)
(* 1: the equation of level 1, and the degree 1 of k(j) over itself in the   *)
(* form of the theorem on the degree of level N over k(j)).                  *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_RING_LEVEL_ONE = prove
 (`!(k:A ring) (k0:B ring) q v (red:B->A).
        valuation_subring k0 v /\ field k /\ prime q /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k
        ==> valuation_subring (x0_function_field k0 1)
              (modular_localized (k0,k) v red 1) /\
            ring_homomorphism
             (subring_generated (x0_function_field k0 1)
                (modular_localized (k0,k) v red 1),
              x0_function_field k 1)
             (modular_red_loc_hom (k0,k) v red 1) /\
            IMAGE (modular_red_loc_hom (k0,k) v red 1)
                  (modular_localized (k0,k) v red 1) =
            ring_carrier(x0_function_field k 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `1` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  REWRITE_TAC[ARITH_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `mm:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`;
    `c:num->num->int`; `mm:num`] X0N_GAUSS_REGULAR_PROLONGATION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_SURJECTIVE_KERNEL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC
        RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI THEN
        EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
    REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of the field of level n m over l is a ring    *)
(* automorphism of that field over the constants (it lies in its Galois      *)
(* group over l: BASE_CHANGE_AUT_IN_GALOIS_GROUP of FLT/                     *)
(* modcurve_basechangegal.ml; the statement with the Galois group is         *)
(* ATKIN_LEHNER_BAR_IN_GALOIS_GROUP of FLT/drlevelgeomautplace.ml, and       *)
(* ATKIN_LEHNER_BAR_RING_HOMOMORPHISM of FLT/mg_x0model_order_base.ml        *)
(* is the homomorphism part, proved the same way).                           *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_BAR_AUTOMORPHISM = prove
 (`!(l:B ring) (h:real->B) n m.
        field l /\ ring_homomorphism(rational_field,l) h
        ==> ring_automorphism (modular_function_field_bar l h (n * m))
                              (atkin_lehner_bar l h n m) /\
            (!a. a IN ring_carrier l
                 ==> atkin_lehner_bar l h n m (laurent_const l a) =
                     laurent_const l a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of the function field of X_0(N q) over k0 is  *)
(* a ring automorphism over the constants; on the functions of level N it    *)
(* is the q-substitution, and it takes the q-substitution of such a function *)
(* back to the function (X0NQ_ATKIN_LEHNER_LEGS with the two degeneracy maps *)
(* written out).                                                             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_QEXPAND = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> ring_automorphism (x0_function_field k0 (N * q))
                              (atkin_lehner_bar k0 hq N q) /\
            (!a. a IN ring_carrier k0
                 ==> atkin_lehner_bar k0 hq N q (laurent_const k0 a) =
                     laurent_const k0 a) /\
            (!x. x IN ring_carrier(x0_function_field k0 N)
                 ==> atkin_lehner_bar k0 hq N q x = laurent_qexpand k0 q x /\
                     atkin_lehner_bar k0 hq N q (laurent_qexpand k0 q x) =
                     x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    ASSUME_TAC(el 0 cl) THEN ASSUME_TAC(el 1 cl)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `x:((1->num)->B)#((1->num)->B)->bool`] X0NQ_ATKIN_LEHNER_LEGS) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar]);;

(* ========================================================================= *)
(* 2. THE RESIDUES OF A GAUSS PROLONGATION ON THE GENERATORS OF THE ORDER.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Gauss prolongation (w1,r1) of v to the function field of X_0(N q): a    *)
(* regular prolongation with residue field the function field of X_0(N)      *)
(* over k whose ring is the set of the fractions of series with coefficients *)
(* in v and whose residue map reduces the coefficients of such series. For   *)
(* a function f with f s = t, where s and t are functions with coefficients  *)
(* in v and the reduction of s is not 0: f lies in w1 and its residue times  *)
(* the reduction of s is the reduction of t.                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_PROLONGATION_FRACTION = prove
 (`!(k:A ring) (k0:B ring) N q v (red:B->A) w1 r1 f s t.
        regular_prolongation (k0,x0_function_field k0 (N * q))
          (laurent_const k0) v
          (x0_function_field k N,laurent_const k o red) (w1,r1) /\
        (!f. f IN ring_carrier(x0_function_field k0 (N * q))
             ==> (f IN w1 <=>
                  ?x y. x IN laurent_integral_coeffs k0 v /\
                        y IN laurent_integral_coeffs k0 v /\
                        ~(laurent_coeffmap (k0,k) red y =
                          ring_0(laurent_field k)) /\
                        ring_mul (laurent_field k0) f y = x)) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(x0_function_field k0 (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,k) red y) /\
        f IN ring_carrier(x0_function_field k0 (N * q)) /\
        s IN laurent_integral_coeffs k0 v /\
        s IN ring_carrier(x0_function_field k0 (N * q)) /\
        t IN laurent_integral_coeffs k0 v /\
        t IN ring_carrier(x0_function_field k0 (N * q)) /\
        ~(laurent_coeffmap (k0,k) red s = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) f s = t
        ==> f IN w1 /\ r1 f IN ring_carrier(x0_function_field k N) /\
            ring_mul (laurent_field k) (r1 f) (laurent_coeffmap (k0,k) red s) =
            laurent_coeffmap (k0,k) red t`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "rp w1def w1res fin sint sin tint tin sne eq" THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN w1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "w1res" (MP_TAC o
    SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "w1res" (MP_TAC o
    SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "rp" (fun th ->
    let cl = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    MP_TAC(SPECL
     [`f:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] (el 11 cl)) THEN
    MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` (el 5 cl))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (x0_function_field (k0:B ring) (N * q)) =
    ring_mul (laurent_field k0) /\
    ring_mul (x0_function_field (k:A ring) N) = ring_mul (laurent_field k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A localized modular ring of a level d whose function field lies in that   *)
(* of X_0(N q) lies in w1, and r1 is its reduction there (for d = 1: the     *)
(* Gauss ring V1 of the j-line; for d = N q: the localized modular ring of   *)
(* X_0(N q) itself).                                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_PROLONGATION_LOCALIZED = prove
 (`!(k:A ring) (k0:B ring) N q v (red:B->A) w1 r1 d.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0) /\ ~(d = 0) /\
        ring_carrier(x0_function_field k0 d) SUBSET
        ring_carrier(x0_function_field k0 (N * q)) /\
        regular_prolongation (k0,x0_function_field k0 (N * q))
          (laurent_const k0) v
          (x0_function_field k N,laurent_const k o red) (w1,r1) /\
        (!f. f IN ring_carrier(x0_function_field k0 (N * q))
             ==> (f IN w1 <=>
                  ?x y. x IN laurent_integral_coeffs k0 v /\
                        y IN laurent_integral_coeffs k0 v /\
                        ~(laurent_coeffmap (k0,k) red y =
                          ring_0(laurent_field k)) /\
                        ring_mul (laurent_field k0) f y = x)) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(x0_function_field k0 (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,k) red y)
        ==> !t. t IN modular_localized (k0,k) v red d
                ==> t IN w1 /\
                    r1 t = modular_red_loc_hom (k0,k) v red d t`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "vs fk hred nz qz dz s1 rp w1def w1res" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "s2" o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl)) [0,"fl"; 4,"t2"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "td2" o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `d:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [5,"mri"; 7,"v1x"; 9,"redin"; 10,"mrc"]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `d:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr1")
    (CONJUNCTS_THEN2 (LABEL_TAC "fr2") (LABEL_TAC "fr3"))) THEN
  SUBGOAL_THEN
   `!z. z IN modular_localized (k0:B ring,k:A ring) v red d
        ==> z IN ring_carrier(x0_function_field k0 (N * q)) /\
            z IN ring_carrier(laurent_field k0)`
  (LABEL_TAC "v1in") THENL
   [USE_THEN "v1x" MP_TAC THEN USE_THEN "s1" MP_TAC THEN
    USE_THEN "s2" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN modular_ring (k0:B ring) v d
        ==> r IN laurent_integral_coeffs k0 v /\
            r IN ring_carrier(x0_function_field k0 (N * q)) /\
            laurent_coeffmap (k0,k) (red:B->A) r IN
            ring_carrier(laurent_field k)`
  (LABEL_TAC "mrin") THENL
   [X_GEN_TAC `r:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "mri" MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC[];
      USE_THEN "fr3" (MP_TAC o
        SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th -> USE_THEN "v1in" (fun v1 ->
        MP_TAC(MATCH_MP v1 th))) THEN
      SIMP_TAC[];
      USE_THEN "mrc" (MP_TAC o
        SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  USE_THEN "fr1" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  USE_THEN "v1in" (MP_TAC o
    SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "mrin" (MP_TAC o
    SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "mrin" (MP_TAC o
    SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `t:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_GAUSS_PROLONGATION_FRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "fr2" (MP_TAC o SPECL
   [`t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) t IN
    ring_carrier(laurent_field k) /\
    modular_red_loc_hom (k0,k) v red d t IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "t2" MP_TAC THEN
      UNDISCH_TAC
       `(r1:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) t IN
        ring_carrier(x0_function_field k N)` THEN
      SET_TAC[];
      USE_THEN "redin" (MP_TAC o
        SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "td2" MP_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_coeffmap (k0:B ring,k:A ring) red s`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* x = j(q^(N q)) lies in w1, with residue j(q^(N q)) over k.                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_PROLONGATION_JQN = prove
 (`!(k:A ring) (k0:B ring) N q v (red:B->A) w1 r1.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(x0_function_field k0 (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,k) red y)
        ==> laurent_qexpand k0 (N * q) (modular_jq k0) IN w1 /\
            r1(laurent_qexpand k0 (N * q) (modular_jq k0)) =
            laurent_qexpand k (N * q) (modular_jq k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hred nz qz w1res" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl)) [4,"s2"; 8,"xin"]) THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring)) IN
    laurent_integral_coeffs k0 v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `N * q`]
      MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT] THEN
    USE_THEN "xin" MP_TAC THEN USE_THEN "s2" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "w1res" (MP_TAC o
    SPEC `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution takes V1 and x into w1: on V1 it is the       *)
(* q-substitution, and the residue of the image of t is the q-substitution   *)
(* of the reduction of t; the image of x is j(q^N), with residue j(q^N)      *)
(* over k.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_PROLONGATION_ATKIN_LEHNER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) w1 r1.
        ring_homomorphism(rational_field,k0) hq /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        regular_prolongation (k0,x0_function_field k0 (N * q))
          (laurent_const k0) v
          (x0_function_field k N,laurent_const k o red) (w1,r1) /\
        (!f. f IN ring_carrier(x0_function_field k0 (N * q))
             ==> (f IN w1 <=>
                  ?x y. x IN laurent_integral_coeffs k0 v /\
                        y IN laurent_integral_coeffs k0 v /\
                        ~(laurent_coeffmap (k0,k) red y =
                          ring_0(laurent_field k)) /\
                        ring_mul (laurent_field k0) f y = x)) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(x0_function_field k0 (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,k) red y)
        ==> (!t. t IN modular_localized (k0,k) v red 1
                 ==> atkin_lehner_bar k0 hq N q t IN w1 /\
                     r1(atkin_lehner_bar k0 hq N q t) =
                     laurent_qexpand k q
                       (modular_red_loc_hom (k0,k) v red 1 t)) /\
            atkin_lehner_bar k0 hq N q
              (laurent_qexpand k0 (N * q) (modular_jq k0)) IN w1 /\
            r1(atkin_lehner_bar k0 hq N q
                 (laurent_qexpand k0 (N * q) (modular_jq k0))) =
            laurent_qexpand k N (modular_jq k)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hq vs fk hred nz pq nd rp w1def w1res" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fl0"; 3,"s1"; 4,"s2"; 8,"xin"]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [3,"sN"; 4,"sNl"; 8,"jNin"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fl"; 3,"t1"; 4,"t2"]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [5,"mri"; 7,"v1x"; 9,"redin"; 10,"mrc"]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr1")
    (CONJUNCTS_THEN2 (LABEL_TAC "fr2") (LABEL_TAC "fr3"))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aut")
    (CONJUNCTS_THEN2 (LABEL_TAC "fix") (LABEL_TAC "legs"))) THEN
  USE_THEN "aut" (LABEL_TAC "alhom" o REWRITE_RULE[ring_endomorphism] o
    MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  SUBGOAL_THEN
   `!z. z IN modular_localized (k0:B ring,k:A ring) v red 1
        ==> z IN ring_carrier(x0_function_field k0 (N * q)) /\
            z IN ring_carrier(laurent_field k0) /\
            atkin_lehner_bar k0 hq N q z = laurent_qexpand k0 q z /\
            laurent_qexpand k0 q z IN
            ring_carrier(x0_function_field k0 (N * q))`
  (LABEL_TAC "v1all") THENL
   [X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 1)`
    ASSUME_TAC THENL
     [USE_THEN "v1x" MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 N) /\
      z IN ring_carrier(x0_function_field k0 (N * q))`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "sN" MP_TAC THEN USE_THEN "s1" MP_TAC THEN
      POP_ASSUM MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "legs" (MP_TAC o
      SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`x0_function_field (k0:B ring) (N * q)`;
      `x0_function_field (k0:B ring) (N * q)`;
      `atkin_lehner_bar (k0:B ring) hq N q`;
      `z:((1->num)->B)#((1->num)->B)->bool`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "s2" MP_TAC THEN
    UNDISCH_TAC
     `(z:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 (N * q))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN modular_ring (k0:B ring) v 1
        ==> r IN modular_localized (k0,k) v red 1 /\
            r IN laurent_integral_coeffs k0 v /\
            laurent_coeffmap (k0,k) (red:B->A) r IN
            ring_carrier(laurent_field k)`
  (LABEL_TAC "mrall") THENL
   [X_GEN_TAC `r:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "fr3" (MP_TAC o
        SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      USE_THEN "mri" MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC[];
      USE_THEN "mrc" (MP_TAC o
        SPEC `r:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "fr1" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC)) THEN
    MAP_EVERY (fun z ->
      USE_THEN "mrall" (MP_TAC o SPEC z) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    MAP_EVERY (fun z ->
      USE_THEN "v1all" (MP_TAC o SPEC z) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `v:B->bool`; `q:num`;
      `r:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `v:B->bool`; `q:num`;
      `s:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`;
      `r:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`;
      `s:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `q:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `laurent_coeffmap (k0:B ring,k:A ring) red s`]
      LAURENT_QEXPAND_EQ_ZERO_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `modular_red_loc_hom (k0:B ring,k:A ring) v red 1 t IN
      ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [USE_THEN "redin" (MP_TAC o
        SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "t1" MP_TAC THEN
      USE_THEN "t2" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`;
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand k0 q (t:((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_qexpand k0 q (s:((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_qexpand k0 q (r:((1->num)->B)#((1->num)->B)->bool)`]
      X0NQ_GAUSS_PROLONGATION_FRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "fr2" (MP_TAC o SPECL
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`modular_red_loc_hom (k0:B ring,k:A ring) v red 1 t`;
      `laurent_coeffmap (k0:B ring,k:A ring) red s`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (laurent_qexpand k0 q t) IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [USE_THEN "t2" MP_TAC THEN
      UNDISCH_TAC
       `(r1:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))
        (laurent_qexpand k0 q t) IN ring_carrier(x0_function_field k N)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (k:A ring)`;
      `laurent_qexpand k q (laurent_coeffmap (k0:B ring,k:A ring) red s)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `atkin_lehner_bar k0 hq N q
      (laurent_qexpand k0 (N * q) (modular_jq k0)) =
    laurent_qexpand k0 N (modular_jq (k0:B ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_qexpand k0 (N * q) (modular_jq k0) =
      laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq (k0:B ring)))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN
      ASM_SIMP_TAC[MODULAR_JQ];
      USE_THEN "legs" (MP_TAC o
        SPEC `laurent_qexpand k0 N (modular_jq (k0:B ring))`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`x0_function_field (k0:B ring) (N * q)`;
    `x0_function_field (k0:B ring) (N * q)`;
    `atkin_lehner_bar (k0:B ring) hq N q`;
    `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 N (modular_jq (k0:B ring)) IN
    laurent_integral_coeffs k0 v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `N:num`]
      MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT] THEN
    USE_THEN "jNin" MP_TAC THEN USE_THEN "sNl" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "w1res" (MP_TAC o
    SPEC `laurent_qexpand k0 N (modular_jq (k0:B ring))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. TWO RESIDUE MAPS INTO THE FUNCTION FIELD OF X_0(N) IN CHARACTERISTIC   *)
(* q THAT ARE JOINTLY SURJECTIVE.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The preimage of a subfield under a ring homomorphism of a field.          *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_OF_FIELD_HOMOMORPHIC_PREIMAGE = prove
 (`!(f:A->B) k l s.
        field k /\ ring_homomorphism (k,l) f /\ s subfield_of l
        ==> {x | x IN ring_carrier k /\ f x IN s} subfield_of k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `f:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-substitution tw of the function field kap of X_0(N) over an         *)
(* algebraically closed field of characteristic q has prime degree q. So a   *)
(* subfield of kap that contains the constants, tw j, tw j(q^N) (hence       *)
(* tw(kap)) and one element that is not a q-substitution is kap.             *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_INTERMEDIATE = prove
 (`!(k:A ring) q N s z.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        s subfield_of x0_function_field k N /\
        (!a. a IN ring_carrier k ==> laurent_const k a IN s) /\
        laurent_qexpand k q (modular_jq k) IN s /\
        laurent_qexpand k q (laurent_qexpand k N (modular_jq k)) IN s /\
        z IN s /\
        (!y. y IN ring_carrier(laurent_field k)
             ==> ~(laurent_qexpand k q y = z))
        ==> s = ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch nz sf sc sj sx zs zn" THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cl) THEN LABEL_TAC "deg" (el 1 cl)) THEN
  USE_THEN "fin" (LABEL_TAC "fe" o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  USE_THEN "fe" (LABEL_TAC "hom" o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [2,"fkap"; 3,"t1"; 4,"t2"; 6,"j1"; 7,"c1"; 8,"jn"]) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand k q)
          (ring_carrier(x0_function_field (k:A ring) N)) SUBSET s`
  (LABEL_TAC "im") THENL
   [MP_TAC(ISPECL
     [`laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) N`;
      `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      SUBFIELD_OF_FIELD_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`;
      `{x | x IN ring_carrier(x0_function_field (k:A ring) N) /\
            laurent_qexpand k q x IN s}`]
      X0_FUNCTION_FIELD_SUBSET_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
        USE_THEN "c1" (MP_TAC o SPEC `a:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "t1" MP_TAC THEN SET_TAC[];
        USE_THEN "j1" MP_TAC THEN USE_THEN "t1" MP_TAC THEN SET_TAC[]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    FIELD_EXTENSION_PRIME_DEGREE_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `z:((1->num)->A)#((1->num)->A)->bool` o
    GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "zn" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  USE_THEN "t2" MP_TAC THEN
  UNDISCH_TAC
   `(y:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(x0_function_field k N)` THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(N) over a field of prime characteristic q not   *)
(* dividing N is finite of degree psi(N) over the field of the j-line (the   *)
(* theorem on that degree, with its base field written as the function       *)
(* field of level 1).                                                        *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_FINITE_OVER_LEVEL_ONE = prove
 (`!(k:A ring) q N.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\ ~(q divides N)
        ==> finite_extension (x0_function_field k 1,x0_function_field k N) I /\
            extension_degree (x0_function_field k 1,x0_function_field k N) I =
            dedekind_psi N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`]
    RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI) THEN
  ASM_SIMP_TAC[GSYM X0_FUNCTION_FIELD_ONE_INSERT] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `N:num` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[LT_NZ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of a ring homomorphism rho of a ring T into kap is kap, if it   *)
(* contains the image of the field of the j-line under a finite extension g  *)
(* (so that it is a field), the constants, tw j, tw j(q^N) and an element    *)
(* that is not a q-substitution.                                             *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_HOMOMORPHIC_IMAGE_EQ = prove
 (`!(k:A ring) q N (R:C ring) tt rho gg z.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ tt subring_of R /\
        ring_homomorphism (subring_generated R tt,x0_function_field k N) rho /\
        finite_extension (x0_function_field k 1,x0_function_field k N) gg /\
        IMAGE gg (ring_carrier(x0_function_field k 1)) SUBSET IMAGE rho tt /\
        (!a. a IN ring_carrier k ==> laurent_const k a IN IMAGE rho tt) /\
        laurent_qexpand k q (modular_jq k) IN IMAGE rho tt /\
        laurent_qexpand k q (laurent_qexpand k N (modular_jq k)) IN
        IMAGE rho tt /\
        z IN IMAGE rho tt /\
        (!y. y IN ring_carrier(laurent_field k)
             ==> ~(laurent_qexpand k q y = z))
        ==> IMAGE rho tt = ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_INTERMEDIATE THEN
  MAP_EVERY EXISTS_TAC
   [`q:num`; `z:((1->num)->A)#((1->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`gg:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `x0_function_field (k:A ring) 1`; `x0_function_field (k:A ring) N`;
    `IMAGE (rho:C->((1->num)->A)#((1->num)->A)->bool) tt`]
    SUBRING_OF_ALGEBRAIC_EXTENSION_IMP_SUBFIELD) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `subring_generated (R:C ring) tt` THEN
  ASM_SIMP_TAC[SUBRING_OF_SUBRING_GENERATED_SUBRING_EQ; SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Two ring homomorphisms of a ring T onto fields are jointly surjective as  *)
(* soon as each has an element in the kernel of the other that it does not   *)
(* kill.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISMS_JOINTLY_SURJECTIVE = prove
 (`!(R:C ring) (K1:D ring) (K2:E ring) tt rho1 rho2 ea eb.
        field K1 /\ field K2 /\ tt subring_of R /\
        ring_homomorphism (subring_generated R tt,K1) rho1 /\
        ring_homomorphism (subring_generated R tt,K2) rho2 /\
        IMAGE rho1 tt = ring_carrier K1 /\ IMAGE rho2 tt = ring_carrier K2 /\
        ea IN tt /\ ~(rho1 ea = ring_0 K1) /\ rho2 ea = ring_0 K2 /\
        eb IN tt /\ rho1 eb = ring_0 K1 /\ ~(rho2 eb = ring_0 K2)
        ==> !x y. x IN ring_carrier K1 /\ y IN ring_carrier K2
                  ==> ?z. z IN tt /\ rho1 z = x /\ rho2 z = y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "f1 f2 ts h1 h2 i1 i2 e1t e1a e1b e2t e2a e2b" THEN
  MP_TAC(ISPECL [`R:C ring`; `K1:D ring`; `tt:C->bool`; `rho1:C->D`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"c1"; 4,"a1"; 6,"m1"]) THEN
  MP_TAC(ISPECL [`R:C ring`; `K2:E ring`; `tt:C->bool`; `rho2:C->E`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"c2"; 4,"a2"; 6,"m2"]) THEN
  MAP_EVERY X_GEN_TAC [`x:D`; `y:E`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(rho1:C->D) ea IN ring_carrier K1 /\ (rho2:C->E) eb IN ring_carrier K2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. a IN tt /\
        (rho1:C->D) a = ring_mul K1 x (ring_inv K1 (rho1(ea:C)))`
  (X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `ring_mul K1 x (ring_inv K1 ((rho1:C->D) ea)) IN IMAGE rho1 (tt:C->bool)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. b IN tt /\
        (rho2:C->E) b = ring_mul K2 y (ring_inv K2 (rho2(eb:C)))`
  (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `ring_mul K2 y (ring_inv K2 ((rho2:C->E) eb)) IN IMAGE rho2 (tt:C->bool)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R (a:C) ea IN tt /\ ring_mul R (b:C) eb IN tt /\
    (rho1:C->D) b IN ring_carrier K1 /\ (rho2:C->E) a IN ring_carrier K2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  EXISTS_TAC `ring_add R (ring_mul R (a:C) ea) (ring_mul R b eb)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_ADD];
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; GSYM RING_MUL_ASSOC;
                 FIELD_MUL_LINV; RING_MUL_RID; RING_MUL; RING_INV];
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; GSYM RING_MUL_ASSOC;
                 FIELD_MUL_LINV; RING_MUL_RID; RING_MUL; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* THE JOINT SURJECTIVITY. Let rho1, rho2 be ring homomorphisms of a ring T  *)
(* into kap, the function field of X_0(N) over an algebraically closed field *)
(* k of characteristic q not dividing N, such that every y of the field of   *)
(* the j-line is rho1 t for some t with rho2 t = tw y (tw the                *)
(* q-substitution), and x an element of T with rho1 x = j(q^(N q)) and       *)
(* rho2 x = j(q^N). Then (rho1,rho2) maps T onto kap x kap: both images are  *)
(* kap (X0_FUNCTION_FIELD_HOMOMORPHIC_IMAGE_EQ: j and j(q^N) are not         *)
(* q-substitutions), and for t0, t1 with rho2 t0 = j, rho1 t1 = j(q^N) the   *)
(* elements t0^q - j' (rho1 j' = j) and t1^q - x separate the two maps: a    *)
(* q-th power of kap is a q-substitution.                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_RESIDUES_JOINTLY_SURJECTIVE = prove
 (`!(k:A ring) q N (R:C ring) tt rho1 rho2 xx.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(q divides N) /\ tt subring_of R /\
        ring_homomorphism
         (subring_generated R tt,x0_function_field k N) rho1 /\
        ring_homomorphism
         (subring_generated R tt,x0_function_field k N) rho2 /\
        (!y. y IN ring_carrier(x0_function_field k 1)
             ==> ?t. t IN tt /\ rho1 t = y /\
                     rho2 t = laurent_qexpand k q y) /\
        xx IN tt /\
        rho1 xx = laurent_qexpand k (N * q) (modular_jq k) /\
        rho2 xx = laurent_qexpand k N (modular_jq k)
        ==> !x y. x IN ring_carrier(x0_function_field k N) /\
                  y IN ring_carrier(x0_function_field k N)
                  ==> ?z. z IN tt /\ rho1 z = x /\ rho2 z = y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac pq ch nz nd ts h1 h2 hv xt x1 x2" THEN
  SUBGOAL_THEN `field (k:A ring)` (LABEL_TAC "fk") THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  USE_THEN "pq" (LABEL_TAC "qz" o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fl"; 2,"fkap"; 3,"t1"; 4,"t2"; 6,"j1"; 7,"c1"; 8,"jn"]) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jl" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
  (LABEL_TAC "jk") THENL
   [USE_THEN "j1" MP_TAC THEN USE_THEN "t1" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fin" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_FINITE_OVER_LEVEL_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fin1" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field (k:A ring) 1,x0_function_field k N)
                     (laurent_qexpand k q)`
  (LABEL_TAC "fin2") THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) 1`;
      `x0_function_field (k:A ring) N`; `x0_function_field (k:A ring) N`]
      FINITE_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  (* The three identities in characteristic q. *)
  SUBGOAL_THEN
   `laurent_qexpand k q (modular_jq (k:A ring)) =
    ring_pow (x0_function_field k N) (modular_jq k) q /\
    laurent_qexpand k q (laurent_qexpand k N (modular_jq k)) =
    laurent_qexpand k (N * q) (modular_jq k) /\
    ring_pow (x0_function_field k N) (laurent_qexpand k N (modular_jq k)) q =
    laurent_qexpand k (N * q) (modular_jq k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1")
    (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "p3"))) THENL
   [REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR; MODULAR_JQN_POW_CHAR;
                 LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  (* The rules of rho1, rho2 on T. *)
  MP_TAC(ISPECL
   [`R:C ring`; `x0_function_field (k:A ring) N`; `tt:C->bool`;
    `rho1:C->((1->num)->A)#((1->num)->A)->bool`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl)) [0,"r1c"; 5,"r1s"]) THEN
  MP_TAC(ISPECL
   [`R:C ring`; `x0_function_field (k:A ring) N`; `tt:C->bool`;
    `rho2:C->((1->num)->A)#((1->num)->A)->bool`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl)) [0,"r2c"; 5,"r2s"]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (R:C ring) tt) = tt`
  (LABEL_TAC "ct") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t n. t IN tt
           ==> (rho1:C->((1->num)->A)#((1->num)->A)->bool)
                 (ring_pow R t n) =
               ring_pow (x0_function_field k N) (rho1 t) n) /\
    (!t n. t IN tt
           ==> (rho2:C->((1->num)->A)#((1->num)->A)->bool)
                 (ring_pow R t n) =
               ring_pow (x0_function_field k N) (rho2 t) n)`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1p") (LABEL_TAC "r2p")) THENL
   [USE_THEN "h1" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    USE_THEN "h2" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* An element of T over j. *)
  USE_THEN "hv" (MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tj:C` (CONJUNCTS_THEN2 (LABEL_TAC "tjt")
    (CONJUNCTS_THEN2 (LABEL_TAC "tj1") (LABEL_TAC "tj2")))) THEN
  (* A q-th power of kap is a q-substitution; j and j(q^N) are not. *)
  SUBGOAL_THEN
   `!u. u IN ring_carrier(x0_function_field (k:A ring) N)
        ==> ~(ring_pow (x0_function_field k N) u q = modular_jq k) /\
            ~(ring_pow (x0_function_field k N) u q =
              laurent_qexpand k N (modular_jq k))`
  (LABEL_TAC "npow") THENL
   [X_GEN_TAC `u:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `u:((1->num)->A)#((1->num)->A)->bool`]
      X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN
     `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [USE_THEN "t2" MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `y:((1->num)->A)#((1->num)->A)->bool`]
      MODULAR_JQ_QEXPAND_NOT_QEXPAND) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `1`;
      `y:((1->num)->A)#((1->num)->A)->bool`]
      MODULAR_JQ_QEXPAND_NOT_QEXPAND) THEN
    ASM_SIMP_TAC[ARITH_EQ; DIVIDES_ONE; LAURENT_QEXPAND_1] THEN
    ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  (* Both images are kap. *)
  SUBGOAL_THEN
   `IMAGE (rho1:C->((1->num)->A)#((1->num)->A)->bool) tt =
    ring_carrier(x0_function_field k N)`
  (LABEL_TAC "im1") THENL
   [MATCH_MP_TAC X0_FUNCTION_FIELD_HOMOMORPHIC_IMAGE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `R:C ring`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `modular_jq (k:A ring)`] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "hv" (MP_TAC o
        SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      USE_THEN "hv" (MP_TAC o SPEC `laurent_const (k:A ring) a`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_pow (R:C ring) tj q` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBRING_POW];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `xx:C` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `tj:C` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `q:num`; `1`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
        MODULAR_JQ_QEXPAND_NOT_QEXPAND) THEN
      ASM_SIMP_TAC[ARITH_EQ; DIVIDES_ONE; LAURENT_QEXPAND_1] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rho2:C->((1->num)->A)#((1->num)->A)->bool) tt =
    ring_carrier(x0_function_field k N)`
  (LABEL_TAC "im2") THENL
   [MATCH_MP_TAC X0_FUNCTION_FIELD_HOMOMORPHIC_IMAGE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `R:C ring`; `laurent_qexpand (k:A ring) q`;
      `laurent_qexpand k N (modular_jq (k:A ring))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "hv" (MP_TAC o
        SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      USE_THEN "hv" (MP_TAC o SPEC `laurent_const (k:A ring) a`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `laurent_qexpand k q (laurent_const (k:A ring) a) = laurent_const k a`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; MESON_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `tj:C` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_pow (R:C ring) xx q` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBRING_POW];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `xx:C` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_JQ_QEXPAND_NOT_QEXPAND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The separating elements. *)
  SUBGOAL_THEN
   `?s1. s1 IN tt /\
         (rho1:C->((1->num)->A)#((1->num)->A)->bool) s1 =
         laurent_qexpand k N (modular_jq (k:A ring))`
  (X_CHOOSE_THEN `s1:C` (CONJUNCTS_THEN2 (LABEL_TAC "s1t")
    (LABEL_TAC "s11"))) THENL
   [USE_THEN "jn" MP_TAC THEN USE_THEN "im1" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s0. s0 IN tt /\
         (rho2:C->((1->num)->A)#((1->num)->A)->bool) s0 =
         modular_jq (k:A ring)`
  (X_CHOOSE_THEN `s0:C` (CONJUNCTS_THEN2 (LABEL_TAC "s0t")
    (LABEL_TAC "s02"))) THENL
   [USE_THEN "jk" MP_TAC THEN USE_THEN "im2" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow R (s0:C) q IN tt /\ ring_pow R (s1:C) q IN tt`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho1:C->((1->num)->A)#((1->num)->A)->bool) s0 IN
    ring_carrier(x0_function_field k N) /\
    (rho2:C->((1->num)->A)#((1->num)->A)->bool) s1 IN
    ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (N * q) (modular_jq (k:A ring)) IN
    ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [USE_THEN "r1c" (MP_TAC o SPEC `xx:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_JOINTLY_SURJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`R:C ring`; `ring_sub R (ring_pow R (s0:C) q) tj`;
    `ring_sub R (ring_pow R (s1:C) q) xx`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_SUB];
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW] THEN
    USE_THEN "npow" (MP_TAC o SPEC
     `(rho1:C->((1->num)->A)#((1->num)->A)->bool) s0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_POW];
    ASM_SMT_TAC[IN_SUBRING_SUB];
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_SUB_REFL];
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW] THEN
    USE_THEN "npow" (MP_TAC o SPEC
     `(rho2:C->((1->num)->A)#((1->num)->A)->bool) s1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* 4. THE ORDER T = V1[j(q^(N q))] AND THE COMMON INTEGERS.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two legs over the residue field of the j-line: for a ring             *)
(* homomorphism red1 of a ring r onto k(j), the function field kap of        *)
(* X_0(N) is a finite extension of r modulo the kernel through red1 (degree  *)
(* psi(N)) and through the q-substitution of red1 (degree q psi(N)); the     *)
(* degrees add up to psi(N q).                                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_RESIDUE_LEGS_LEVEL_ONE = prove
 (`!(k:A ring) q N (r:C ring) red1.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(q divides N) /\
        ring_epimorphism (r,x0_function_field k 1) red1
        ==> ?m f1 f2.
              maximal_ideal r m /\
              finite_extension (quotient_ring r m,x0_function_field k N) f1 /\
              finite_extension (quotient_ring r m,x0_function_field k N) f2 /\
              (!a. a IN ring_carrier r
                   ==> f1(ring_coset r m a) = red1 a) /\
              (!a. a IN ring_carrier r
                   ==> f2(ring_coset r m a) = laurent_qexpand k q (red1 a)) /\
              extension_degree (quotient_ring r m,x0_function_field k N) f1 +
              extension_degree (quotient_ring r m,x0_function_field k N) f2 =
              dedekind_psi (N * q)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch nz nd epi" THEN
  SUBGOAL_THEN `field (k:A ring)` (LABEL_TAC "fk") THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "f1" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cl) THEN LABEL_TAC "deg" (el 1 cl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_FINITE_OVER_LEVEL_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin1") (LABEL_TAC "deg1")) THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field (k:A ring) 1,x0_function_field k N)
                     (laurent_qexpand k q) /\
    extension_degree (x0_function_field (k:A ring) 1,x0_function_field k N)
                     (laurent_qexpand k q) = dedekind_psi N * q`
  (CONJUNCTS_THEN2 (LABEL_TAC "fin2") (LABEL_TAC "deg2")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
        `laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) 1`;
        `x0_function_field (k:A ring) N`; `x0_function_field (k:A ring) N`]
        FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`I:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
        `laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) 1`;
        `x0_function_field (k:A ring) N`; `x0_function_field (k:A ring) N`]
        EXTENSION_DEGREE_TOWER_LAW) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; I_O_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:C ring`; `x0_function_field (k:A ring) 1`;
    `x0_function_field (k:A ring) N`;
    `red1:C->((1->num)->A)#((1->num)->A)->bool`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`]
    RING_EPIMORPHISM_RESIDUE_LEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "max")
   (CONJUNCTS_THEN2 (LABEL_TAC "l1c")
     (CONJUNCTS_THEN2 (LABEL_TAC "l1f") (LABEL_TAC "l1d")))) THEN
  MP_TAC(ISPECL
   [`r:C ring`; `x0_function_field (k:A ring) 1`;
    `x0_function_field (k:A ring) N`;
    `red1:C->((1->num)->A)#((1->num)->A)->bool`;
    `laurent_qexpand (k:A ring) q`]
    RING_EPIMORPHISM_RESIDUE_LEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [1,"l2c"; 2,"l2f"; 3,"l2d"]) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_kernel (r:C ring,x0_function_field (k:A ring) 1) red1`;
    `(I:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) o
     ring_quotient_lift r
      (ring_kernel (r:C ring,x0_function_field (k:A ring) 1) red1) red1`;
    `laurent_qexpand (k:A ring) q o
     ring_quotient_lift r
      (ring_kernel (r:C ring,x0_function_field (k:A ring) 1) red1) red1`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_MUL_PRIME] THEN CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* The order is a finite algebra over the Gauss ring V1 of the j-line:       *)
(* x = j(q^(N q)) is a root of the modular equation of level N q, monic      *)
(* over Z[j] (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL). V1 generates the    *)
(* same ring in k0(j) and in the function field of X_0(N q).                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_ORDER_FINITE = prove
 (`!(k:A ring) (k0:B ring) N q v (red:B->A).
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0)
        ==> modular_localized (k0,k) v red 1 subring_of
            x0_function_field k0 1 /\
            modular_localized (k0,k) v red 1 subring_of
            x0_function_field k0 (N * q) /\
            subring_generated (x0_function_field k0 1)
              (modular_localized (k0,k) v red 1) =
            subring_generated (x0_function_field k0 (N * q))
              (modular_localized (k0,k) v red 1) /\
            modular_jq k0 IN modular_localized (k0,k) v red 1 /\
            finite_algebra
             (subring_generated (x0_function_field k0 (N * q))
                (modular_localized (k0,k) v red 1),
              subring_generated (x0_function_field k0 (N * q))
               (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
                modular_localized (k0,k) v red 1)) I`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hred nz qz" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fl0"; 3,"s1"; 4,"s2"; 8,"xin"]) THEN
  MP_TAC(ISPEC `k0:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jl" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl)) [6,"v1l"; 7,"v1x"]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr3" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red 1 SUBSET
    ring_carrier(x0_function_field k0 (N * q)) /\
    modular_localized (k0:B ring,k:A ring) v red 1 SUBSET
    ring_carrier(laurent_field k0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "v1X") (LABEL_TAC "v1L")) THENL
   [USE_THEN "v1x" MP_TAC THEN USE_THEN "s1" MP_TAC THEN
    USE_THEN "s2" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red 1 subring_of
    x0_function_field k0 1 /\
    modular_localized (k0:B ring,k:A ring) v red 1 subring_of
    x0_function_field k0 (N * q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub1") (LABEL_TAC "subX")) THENL
   [REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (x0_function_field k0 1)
      (modular_localized (k0:B ring,k:A ring) v red 1) =
    subring_generated (x0_function_field k0 (N * q))
      (modular_localized (k0,k) v red 1)`
  (LABEL_TAC "req") THENL
   [TRANS_TAC EQ_TRANS
     `subring_generated (laurent_field k0)
        (modular_localized (k0:B ring,k:A ring) v red 1)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBFIELD_GENERATED_SUBRING THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k0 IN modular_localized (k0:B ring,k:A ring) v red 1`
  (LABEL_TAC "jv") THENL
   [USE_THEN "fr3" (MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `N * q` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `mm:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_localized (k0:B ring,k:A ring) v red 1`;
    `N * q`; `c:num->num->int`; `mm:num`; `1`]
    MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
  ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`;
    `IMAGE (laurent_const k0) (ring_carrier k0) UNION
     {modular_jq (k0:B ring), laurent_qexpand k0 (N * q) (modular_jq k0)}`;
    `modular_localized (k0:B ring,k:A ring) v red 1`;
    `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`]
    INTEGRAL_ELEMENT_SUBFIELD_GENERATED_INHERIT) THEN
  REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (x0_function_field k0 (N * q))
       (modular_localized (k0:B ring,k:A ring) v red 1)`;
    `x0_function_field (k0:B ring) (N * q)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `{laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))}`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ASM_SIMP_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY;
               RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               RING_HOMOMORPHISM_I; CARRIER_SUBRING_GENERATED_SUBRING;
               IMAGE_I] THEN
  REWRITE_TAC[SET_RULE `{x:A} UNION s = x INSERT s`]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(N q) over k0 has degree psi(N q) over k0(j)     *)
(* (the statement on that degree with its base field written as              *)
(* the function field of level 1), and a subring that contains               *)
(* x = j(q^(N q)) spans it over k0(j).                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_ORDER_SPANNING = prove
 (`!(k0:B ring) (hq:real->B) N q s.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ ~(N = 0) /\ ~(q = 0) /\
        s subring_of x0_function_field k0 (N * q) /\
        laurent_qexpand k0 (N * q) (modular_jq k0) IN s
        ==> extension_degree
             (x0_function_field k0 1,x0_function_field k0 (N * q)) I =
            dedekind_psi (N * q) /\
            ring_spanning
             (x0_function_field k0 1,x0_function_field k0 (N * q)) I s`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 ac alg nz qz ss xs" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` (LABEL_TAC "nqz") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [5,"fe"; 9,"gen"; 10,"base"]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eqNq" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `extension_degree
     (x0_function_field (k0:B ring) 1,x0_function_field k0 (N * q)) I =
    dedekind_psi (N * q)`
  (LABEL_TAC "deg") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      X0F_DEGREE_BAR_OVER_J) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SPANNING_SUBRING_SIMPLE_GENERATOR THEN
  EXISTS_TAC `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))` THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  USE_THEN "fe" (MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `N * q` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[LT_NZ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE MAIN THEOREM. For a Gauss prolongation (w1,r1) of v to the function   *)
(* field of X_0(N q) over k0 and T the ring generated there by the Gauss     *)
(* ring V1 of the j-line and x = j(q^(N q)):                                 *)
(*  - T lies in w1 and so does its image under the Atkin-Lehner involution   *)
(*    AL;                                                                    *)
(*  - (r1, r1 o AL) maps T onto kap x kap, kap the function field of X_0(N)  *)
(*    over k;                                                                *)
(*  - an f in w1 whose image under AL lies in w1 lies in T.                  *)
(* The last clause is SUBALGEBRA_EQ_COMMON_INTEGERS at the valuation ring    *)
(* V1, the two subrings w1 and w2 = the transform of w1 under AL (a regular  *)
(* prolongation, REGULAR_PROLONGATION_COMAP_AUTOMORPHISM), and the legs of   *)
(* degrees psi(N) and q psi(N) over the residue field k(j) of V1.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_ORDER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) w1 r1.
        (field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         algebraically_closed_field k /\ ~(q divides N) /\
         IMAGE red v = ring_carrier k) /\
        regular_prolongation (k0,modular_function_field_bar k0 hq (N * q))
          (laurent_const k0) v
          (x0_function_field k N,laurent_const k o red) (w1,r1) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
             ==> (f IN w1 <=>
                  ?x y. x IN laurent_integral_coeffs k0 v /\
                        y IN laurent_integral_coeffs k0 v /\
                        ~(laurent_coeffmap (k0,k) red y =
                          ring_0(laurent_field k)) /\
                        ring_mul (laurent_field k0) f y = x)) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,k) red y)
        ==> ring_carrier(subring_generated
              (modular_function_field_bar k0 hq (N * q))
              (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
               modular_localized (k0,k) v red 1)) SUBSET w1 /\
            (!t. t IN ring_carrier(subring_generated
                   (modular_function_field_bar k0 hq (N * q))
                   (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
                    modular_localized (k0,k) v red 1))
                 ==> atkin_lehner_bar k0 hq N q t IN w1) /\
            (!x y. x IN ring_carrier(x0_function_field k N) /\
                   y IN ring_carrier(x0_function_field k N)
                   ==> ?z. z IN ring_carrier(subring_generated
                             (modular_function_field_bar k0 hq (N * q))
                             (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
                              modular_localized (k0,k) v red 1)) /\
                           r1 z = x /\
                           r1(atkin_lehner_bar k0 hq N q z) = y) /\
            (!f. f IN w1 /\ atkin_lehner_bar k0 hq N q f IN w1
                 ==> f IN ring_carrier(subring_generated
                       (modular_function_field_bar k0 hq (N * q))
                       (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
                        modular_localized (k0,k) v red 1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ctx")
   (CONJUNCTS_THEN2 (LABEL_TAC "rp0")
     (CONJUNCTS_THEN2 (LABEL_TAC "w1def0") (LABEL_TAC "w1res0")))) THEN
  USE_THEN "ctx" (fun th ->
    let cl = CONJUNCTS(MATCH_MP X0NQ_ORDER_CONTEXT th) in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"hq"; 1,"vs"; 3,"qz"; 4,"nqz"; 8,"eqNq"]) THEN
  REMOVE_THEN "ctx" (fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fk0"; 1,"ac0"; 2,"alg"; 3,"pq"; 4,"nz"; 6,"fk"; 7,"ch"; 8,"hred";
      9,"ack"; 10,"nd"; 11,"sur"]) THEN
  REMOVE_THEN "eqNq" (fun eq ->
    REWRITE_TAC[eq] THEN
    REMOVE_THEN "rp0" (LABEL_TAC "rp" o REWRITE_RULE[eq]) THEN
    REMOVE_THEN "w1def0" (LABEL_TAC "w1def" o REWRITE_RULE[eq]) THEN
    REMOVE_THEN "w1res0" (LABEL_TAC "w1res" o REWRITE_RULE[eq])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `q:num`; `v:B->bool`; `red:B->A`]
    X0N_GAUSS_RING_LEVEL_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vs1")
   (CONJUNCTS_THEN2 (LABEL_TAC "red1h0") (LABEL_TAC "red1s"))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [2,"fX"; 3,"s1"; 5,"fe"; 8,"xin"]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`]
    X0NQ_GAUSS_ORDER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [1,"subX"; 2,"req"; 4,"fin"]) THEN
  REMOVE_THEN "red1h0" (fun th -> USE_THEN "req" (fun eq ->
    LABEL_TAC "red1h" (REWRITE_RULE[eq] th))) THEN
  USE_THEN "vs1" (fun th -> USE_THEN "req" (fun eq ->
    LABEL_TAC "vr" (REWRITE_RULE[eq]
      (MATCH_MP VALUATION_SUBRING_IMP_VALUATION_RING th)) THEN
    LABEL_TAC "ffr" (REWRITE_RULE[eq]
      (MATCH_MP VALUATION_SUBRING_FIELD_OF_FRACTIONS th)))) THEN
  USE_THEN "fe" (LABEL_TAC "homI" o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  USE_THEN "subX" (LABEL_TAC "v1Xe" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aut")
    (LABEL_TAC "fix" o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `x0_function_field (k0:B ring) (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `atkin_lehner_bar (k0:B ring) hq N q`]
    REGULAR_PROLONGATION_COMAP_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
     `r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "rp2")
       (CONJUNCTS_THEN2 (LABEL_TAC "w2def") (LABEL_TAC "w2res"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`; `1`]
    X0NQ_GAUSS_PROLONGATION_LOCALIZED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a1") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`]
    X0NQ_GAUSS_PROLONGATION_JQN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b1v")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`]
    X0NQ_GAUSS_PROLONGATION_ATKIN_LEHNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a2")
   (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b2v"))) THEN
  USE_THEN "rp" (fun th ->
    let cl = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "w1s" (el 1 cl) THEN LABEL_TAC "w1c" (el 2 cl)) THEN
  USE_THEN "rp2" (fun th ->
    let cl = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "w2s" (el 1 cl)) THEN
  USE_THEN "rp" (LABEL_TAC "r1h" o el 2 o CONJUNCTS o
    REWRITE_RULE[regular_prolongation]) THEN
  USE_THEN "rp2" (LABEL_TAC "r2h" o el 2 o CONJUNCTS o
    REWRITE_RULE[regular_prolongation]) THEN
  (* V1 and x lie in w2, with the residues of their images under AL. *)
  SUBGOAL_THEN
   `(!t. t IN modular_localized (k0:B ring,k:A ring) v red 1
         ==> t IN w2 /\
             (r2:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) t =
             laurent_qexpand k q (modular_red_loc_hom (k0,k) v red 1 t)) /\
    laurent_qexpand k0 (N * q) (modular_jq k0) IN w2 /\
    r2(laurent_qexpand k0 (N * q) (modular_jq k0)) =
    laurent_qexpand k N (modular_jq k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "c2")
    (CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "d2v"))) THENL
   [SUBGOAL_THEN
     `!z. z IN ring_carrier(x0_function_field (k0:B ring) (N * q)) /\
          atkin_lehner_bar k0 hq N q z IN w1
          ==> z IN w2 /\
              (r2:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)) z =
              r1(atkin_lehner_bar k0 hq N q z)`
    (LABEL_TAC "w2in") THENL
     [X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
      USE_THEN "w2def" (MP_TAC o
        SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "w2res" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      USE_THEN "a2" (MP_TAC o
        SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      USE_THEN "w2in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "v1Xe" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "b2v" (SUBST1_TAC o SYM) THEN
      USE_THEN "w2in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The order. *)
  ABBREV_TAC
   `tt = ring_carrier(subring_generated (x0_function_field (k0:B ring) (N * q))
           (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
            modular_localized (k0,k:A ring) v (red:B->A) 1))` THEN
  SUBGOAL_THEN
   `(tt:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of
    x0_function_field k0 (N * q) /\
    laurent_qexpand k0 (N * q) (modular_jq k0) IN tt /\
    modular_localized (k0,k:A ring) v (red:B->A) 1 SUBSET tt /\
    tt SUBSET w1 /\ tt SUBSET w2`
  (CONJUNCTS_THEN2 (LABEL_TAC "tts") (CONJUNCTS_THEN2 (LABEL_TAC "xt")
    (CONJUNCTS_THEN2 (LABEL_TAC "v1t")
      (CONJUNCTS_THEN2 (LABEL_TAC "tw1") (LABEL_TAC "tw2"))))) THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT] THEN USE_THEN "xin" ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN
      USE_THEN "v1Xe" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      REWRITE_TAC[INSERT_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      USE_THEN "a1" (MP_TAC o
        SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      REWRITE_TAC[INSERT_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      USE_THEN "c2" (MP_TAC o
        SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "tts" (LABEL_TAC "ttc" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (x0_function_field (k0:B ring) (N * q)) tt,
      x0_function_field (k:A ring) N)
     (r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) /\
    ring_homomorphism
     (subring_generated (x0_function_field (k0:B ring) (N * q)) tt,
      x0_function_field (k:A ring) N)
     (r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))`
  (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED_MONO THENL
     [EXISTS_TAC `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      EXISTS_TAC `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(x0_function_field (k:A ring) N) /\
          y IN ring_carrier(x0_function_field k N)
          ==> ?z. z IN tt /\
                  (r1:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)) z = x /\
                  (r2:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)) z = y`
  (LABEL_TAC "joint") THENL
   [MATCH_MP_TAC X0NQ_RESIDUES_JOINTLY_SURJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `x0_function_field (k0:B ring) (N * q)`;
      `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    USE_THEN "red1s" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN
    USE_THEN "a1" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "c2" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[] THEN
    USE_THEN "v1t" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The legs, the degree and the span. *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `subring_generated (x0_function_field (k0:B ring) (N * q))
       (modular_localized (k0,k:A ring) v (red:B->A) 1)`;
    `modular_red_loc_hom (k0:B ring,k:A ring) v red 1`]
    X0NQ_RESIDUE_LEGS_LEVEL_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mm:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
     `f1:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`
     (X_CHOOSE_THEN
       `f2:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`
       (fun th ->
          let cl = CONJUNCTS th in
          MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
           [0,"max"; 1,"ff1"; 2,"ff2"; 3,"co1"; 4,"co2"; 5,"dsum"])))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `tt:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_GAUSS_ORDER_SPANNING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "deg") (LABEL_TAC "span")) THEN
  SUBGOAL_THEN
   `finite_algebra
     (subring_generated (x0_function_field (k0:B ring) (N * q))
        (modular_localized (k0,k:A ring) v (red:B->A) 1),
      subring_generated (x0_function_field k0 (N * q)) tt)
     (I:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`
  (LABEL_TAC "fint") THENL
   [EXPAND_TAC "tt" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    USE_THEN "fin" ACCEPT_TAC;
    ALL_TAC] THEN
  (* The content lemma. *)
  MP_TAC(ISPECL
   [`subring_generated (x0_function_field (k0:B ring) (N * q))
       (modular_localized (k0,k:A ring) v (red:B->A) 1)`;
    `x0_function_field (k0:B ring) 1`;
    `x0_function_field (k0:B ring) (N * q)`;
    `x0_function_field (k:A ring) N`; `x0_function_field (k:A ring) N`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `tt:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `mm:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `f1:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `f2:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`]
    SUBALGEBRA_EQ_COMMON_INTEGERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM; I_O_ID] THEN CONJ_TAC THEN
    X_GEN_TAC `a:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THENL
     [USE_THEN "co1" (MP_TAC o
        SPEC `a:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "a1" (MP_TAC o
        SPEC `a:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]];
      USE_THEN "co2" (MP_TAC o
        SPEC `a:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "c2" (MP_TAC o
        SPEC `a:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    DISCH_THEN(LABEL_TAC "common")] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "tw1" ACCEPT_TAC;
    X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "w2def" (MP_TAC o
      SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL
     [USE_THEN "ttc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "tw2" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    DISCH_TAC THEN
    USE_THEN "joint" (MP_TAC o SPECL
     [`x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "w2res" (MP_TAC o
      SPEC `z:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL
     [USE_THEN "tw2" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    USE_THEN "common" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "w2def" (MP_TAC o
      SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL
     [USE_THEN "w1c" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

the_interface := mg_x0model_gaussorder_saved_interface;;
type_invention_error := mg_x0model_gaussorder_saved_tie;;
