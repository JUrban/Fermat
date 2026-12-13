(* ========================================================================= *)
(* GOOD REDUCTION IN CHARACTERISTIC 0: THE TORSION OF Pic0 OF THE RESIDUE    *)
(* CURVE AND THE LIFTING OF TORSION.                                         *)
(*                                                                           *)
(* A covering with one component (FLT/mg_cover_one.ml: a function field      *)
(* l of one variable over an algebraically closed field k with a valuation   *)
(* subring v, and a residue curve fb over the residue field of v, of the     *)
(* same genus) has a specialization curve_chart_sp from Pic0 of l onto Pic0  *)
(* of the residue curve, one to one on the classes killed by n when n is     *)
(* not 0 in the residue field. There the bijection on the n-torsion was      *)
(* left with the count of the n-torsion of the residue curve as an           *)
(* antecedent. Here k has characteristic 0 and the count is proved.          *)
(*                                                                           *)
(* 1. CURVE_CHART_RESIDUE_PIC0_DIVISIBLE  Pic0 of the residue curve is       *)
(*    divisible: the specialization is onto and Pic0 of l is divisible       *)
(*    (CURVE_PIC0_DIVISIBLE).                                                *)
(* 2. CURVE_CHART_RESIDUE_TORSION_CARD_LE  In residue characteristic p,      *)
(*    with every residue constant fixed by a positive power of the p-th      *)
(*    power map, and n not 0 in the residue field: at most n^(2 genus)       *)
(*    classes of the residue curve are killed by n. This is the count of     *)
(*    FLT/mg_pic0_count.ml (the fixed classes of the powers of               *)
(*    Frobenius), whose divisibility antecedent is 1.                        *)
(* 3. CURVE_CHART_SP_TORSION_OF_COUNT  From that bound alone (n not 0 in     *)
(*    the residue field): the n-torsion of the residue curve has at most as  *)
(*    many classes as that of l (which has n^(2 genus): CURVE_PIC0_TORSION_  *)
(*    CARD, and the genera agree); the specialization is an isomorphism of   *)
(*    the n-torsion subgroups; every class of the residue curve killed by n  *)
(*    is the specialization of a class killed by n; the residue curve has    *)
(*    exactly n^(2 genus) classes killed by n; the kernel of the             *)
(*    specialization is uniquely n-divisible.                                *)
(* 4. The same five statements in residue characteristic p, with the         *)
(*    antecedents of 2: CURVE_CHART_SP_TORSION_CARD_LE, CURVE_CHART_SP_      *)
(*    TORSION_ISOMORPHISM_CHAR0, CURVE_CHART_SP_TORSION_LIFT, CURVE_CHART_   *)
(*    RESIDUE_TORSION_CARD, CURVE_CHART_SP_KERNEL_UNIQUELY_DIVISIBLE.        *)
(* 5. CURVE_CHART_SP_TORSION_RESIDUE_CHAR0  The statements of 3 in residue   *)
(*    characteristic 0, for every n not 0 (the count for the residue curve   *)
(*    is then CURVE_PIC0_TORSION_CARD_CHAR0).                                *)
(* 6. CURVE_CHART_SP_TORSION_OVER_PRIME  For the instances: k algebraic      *)
(*    over its prime field, v lying over a prime p, n prime to p; then the   *)
(*    residue field has characteristic p, the residue constants are fixed    *)
(*    by powers of the p-th power map (REGULAR_PROLONGATION_RESIDUE_         *)
(*    FROBENIUS_FIXED) and all of 2 to 4 holds.                              *)
(*                                                                           *)
(* HOW THE PROOFS GO. The exact sequence 0 -> K0 -> Pic0(l) -> Pic0(fb) -> 0 *)
(* of the specialization, with Pic0(l) divisible, shows that the cokernel    *)
(* of the map on n-torsion is K0 / n K0; the bound of 2 and the injectivity  *)
(* on n-torsion make the map on n-torsion onto, hence K0 = n K0, and the     *)
(* injectivity gives the uniqueness of the n-th root in K0. No modular       *)
(* curve occurs.                                                             *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS (seven: Pic0 over an algebraically closed field  *)
(* of characteristic 0 for a finitely generated curve; two lemmas on         *)
(* groups; the residue field of a valuation subring as a quotient ring and   *)
(* as the target of a residue map, and the residue constants over a prime);  *)
(* then 1 to 6.                                                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 17 theorems of this file are kept.  *)

let mg_cover_one_count_saved_tie = !type_invention_error;;
(* The needs lines. Many files are read under the numeral priorities         *)
(* that a fresh load of their own leaves; each chain below is loaded         *)
(* under the priorities of its own fresh load.                               *)
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_pic0_count.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
type_invention_error := false;;
needs "FLT/complexresidues.ml";;
type_invention_error := false;;
needs "FLT/laurentfield.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvecomplex.ml";;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr24.ml";;
type_invention_error := true;;

let mg_cover_one_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The count of the n-torsion and the divisibility of Pic0 over an           *)
(* algebraically closed field of characteristic 0, for a finitely generated  *)
(* curve: CURVE_PIC0_TORSION_CARD and CURVE_PIC0_DIVISIBLE without the       *)
(* transcendental element, as CURVE_PIC0_PRIME_POWER_TORSION_CARD has it     *)
(* for prime powers.                                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_TORSION_CARD_CHAR0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        ~(n = 0)
        ==> {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)}
            HAS_SIZE n EXP (2 * curve_genus (k,l) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_PIC0_TORSION_CARD THEN
  EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
  EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[]);;

let CURVE_PIC0_DIVISIBLE_CHAR0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) n x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        ~(n = 0) /\ x IN group_carrier (curve_pic0 (k,l) h)
        ==> ?y. y IN group_carrier (curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) y n = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
  SIMP_TAC[transcendental_over]);;

(* ------------------------------------------------------------------------- *)
(* An epimorphic image of a group in which every element is an n-th power    *)
(* has the same property.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_DIVISIBLE = prove
 (`!(G:A group) (H:B group) (f:A->B) n.
        group_epimorphism (G,H) f /\
        (!x. x IN group_carrier G
             ==> ?y. y IN group_carrier G /\ group_pow G y n = x)
        ==> !x. x IN group_carrier H
                ==> ?y. y IN group_carrier H /\ group_pow H y n = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (SUBST1_TAC o SYM))
   (LABEL_TAC "dv")) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REMOVE_THEN "dv" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  EXISTS_TAC `(f:A->B) b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN
    USE_THEN "hom" (MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a homomorphism f of an abelian group G is uniquely          *)
(* n-divisible when every element of G is an n-th power, f is one to one on  *)
(* the elements of G killed by n, and every element of the target killed by  *)
(* n is the image of an element of G killed by n.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_KERNEL_UNIQUELY_DIVISIBLE = prove
 (`!(G:A group) (H:B group) (f:A->B) n.
        abelian_group G /\ group_homomorphism (G,H) f /\
        (!x. x IN group_carrier G
             ==> ?y. y IN group_carrier G /\ group_pow G y n = x) /\
        (!x. x IN group_carrier G /\ group_pow G x n = group_id G /\
             f x = group_id H
             ==> x = group_id G) /\
        (!z. z IN group_carrier H /\ group_pow H z n = group_id H
             ==> ?x. x IN group_carrier G /\
                     group_pow G x n = group_id G /\ f x = z)
        ==> !x. x IN group_carrier G /\ f x = group_id H
                ==> ?!y. y IN group_carrier G /\ f y = group_id H /\
                         group_pow G y n = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom dv inj lift" THEN
  USE_THEN "hom" (fun th ->
    LABEL_TAC "fc" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
     (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
    LABEL_TAC "fpow" (MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
    LABEL_TAC "fmul" (MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
    LABEL_TAC "finv" (MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "fx")) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [REMOVE_THEN "inj" (K ALL_TAC) THEN
    REMOVE_THEN "dv" (MP_TAC o SPEC `x:A`) THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zn"))) THEN
    REMOVE_THEN "lift" (MP_TAC o SPEC `(f:A->B) z`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "fc" MATCH_MP_TAC THEN USE_THEN "zc" ACCEPT_TAC;
        USE_THEN "zc" (fun th -> USE_THEN "fpow" (fun fp ->
          REWRITE_TAC[GSYM(MATCH_MP fp th)])) THEN
        USE_THEN "zn" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "fx" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A`
     (CONJUNCTS_THEN2 (LABEL_TAC "tc")
       (CONJUNCTS_THEN2 (LABEL_TAC "tn") (LABEL_TAC "ft")))) THEN
    EXISTS_TAC `group_mul G (z:A) (group_inv G t)` THEN
    SUBGOAL_THEN `group_inv G (t:A) IN group_carrier G` (LABEL_TAC "ic")
    THENL
     [MATCH_MP_TAC GROUP_INV THEN USE_THEN "tc" ACCEPT_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "fmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "finv" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN
      USE_THEN "fc" MATCH_MP_TAC THEN USE_THEN "zc" ACCEPT_TAC;
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GSYM GROUP_INV_POW] THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `y':A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `y:A`; `y':A`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[group_div] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `group_inv G (y':A) IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GSYM GROUP_INV_POW] THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN USE_THEN "xc" ACCEPT_TAC;
    USE_THEN "fmul" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "finv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GROUP_INV_ID] THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* A residue map s of a valuation subring v of k (a ring homomorphism from   *)
(* v whose kernel is the set of nonunits of v, the form of                   *)
(* VALUATION_SUBRING_RESIDUE_ALGCLOSED and REGULAR_PROLONGATION_QUOTIENT)    *)
(* factors through the residue field quotient_ring (subring_generated k v)   *)
(* m by a monomorphism: the two descriptions of the residue field of v       *)
(* agree.                                                                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_RESIDUE_MAP_QUOTIENT = prove
 (`!(k:A ring) v m (fb:C ring) s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_homomorphism (subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
        ==> ?gq. ring_monomorphism
                  (quotient_ring (subring_generated k v) m,fb) gq /\
                 (!a. a IN v
                      ==> gq (ring_coset (subring_generated k v) m a) = s a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs mx hs ker" THEN
  SUBGOAL_THEN `ring_carrier (subring_generated k v) = (v:A->bool)`
  (LABEL_TAC "car") THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  USE_THEN "mx" (LABEL_TAC "idl" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!x:A. x IN m <=> x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))`
  (LABEL_TAC "mem") THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `fb:C ring`; `m:A->bool`; `s:A->C`]
   QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [USE_THEN "hs" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "idl" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gq:(A->bool)->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "gh") (LABEL_TAC "gs"))) THEN
  EXISTS_TAC `gq:(A->bool)->C` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "gs" ACCEPT_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  USE_THEN "gh" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "idl" (fun th -> REWRITE_TAC
   [MATCH_MP QUOTIENT_RING_CARRIER th; MATCH_MP QUOTIENT_RING_0 th]) THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  USE_THEN "gs" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `a:A`]
    RING_COSET_EQ_IDEAL) THEN
  USE_THEN "idl" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a field k of characteristic 0, algebraic over its prime field, and a  *)
(* valuation subring v lying over a prime p: under ANY residue map s of v    *)
(* the target has characteristic p and every residue s a is fixed by a       *)
(* positive power of the p-th power map. This is                             *)
(* VALUATION_LIES_OVER_RESIDUE_FROBENIUS_FIXED, carried from the quotient    *)
(* ring to the residue map.                                                  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_RESIDUE_MAP_FROBENIUS_FIXED = prove
 (`!(k:A ring) v m (fb:C ring) s p.
        ring_char k = 0 /\
        algebraic_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        ring_homomorphism (subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
        ==> ring_char fb = p /\
            (!a. a IN v
                 ==> ?n. 0 < n /\ ring_pow fb (s a) (p EXP n) = s a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "c0 al pr lo hs ker" THEN
  USE_THEN "lo" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [valuation_lies_over] th) in
    LABEL_TAC "vs" (el 0 ths) THEN LABEL_TAC "mx" (el 1 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `fb:C ring`; `s:A->C`]
   VALUATION_SUBRING_RESIDUE_MAP_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gq:(A->bool)->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "gm") (LABEL_TAC "gs"))) THEN
  CONJ_TAC THENL
   [USE_THEN "gm" (SUBST1_TAC o SYM o
      MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_THEN(LABEL_TAC "av") THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (a:A) IN
    ring_carrier (quotient_ring (subring_generated k v) m)`
  (LABEL_TAC "ca") THENL
   [USE_THEN "mx" (fun th -> REWRITE_TAC
     [MATCH_MP QUOTIENT_RING_CARRIER (MATCH_MP MAXIMAL_IMP_RING_IDEAL th)])
    THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:A` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_carrier (subring_generated k v) = (v:A->bool)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring];
      USE_THEN "av" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
    `ring_coset (subring_generated k v) m (a:A)`]
   VALUATION_LIES_OVER_RESIDUE_FROBENIUS_FIXED) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o AP_TERM `gq:(A->bool)->C`)) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "gm" (fun th -> USE_THEN "ca" (fun ca ->
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) ca])) THEN
  USE_THEN "av" (fun th -> USE_THEN "gs" (fun gs ->
    REWRITE_TAC[MATCH_MP gs th])));;

(* ------------------------------------------------------------------------- *)
(* The same for the residue field of a regular prolongation, which is the    *)
(* form in which a covering has its residue curve: over a field k of         *)
(* characteristic 0, algebraic over its prime field, with v lying over a     *)
(* prime p, the residue field fb has characteristic p and every residue      *)
(* constant s a, a in v, is fixed by a positive power of the p-th power map. *)
(* The inner lemma is REGULAR_PROLONGATION_RESIDUE_HOMOMORPHISM of           *)
(* FLT/mf_ssnodeorbits.ml, with its proof: that file is one of the           *)
(* files on modular forms and is not loaded here.                            *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_FROBENIUS_FIXED =
  let lemma = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (w:B->bool) (r:B->C).
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r)
       ==> ring_homomorphism(subring_generated k v,fb) s`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS th) THEN
      STRIP_ASSUME_TAC th) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [valuation_subring]
        (ASSUME `valuation_subring (k:A ring) v`)))) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_neg k (a:A) = ring_sub k (ring_0 k) a` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_SUB_LZERO THEN ASM_SIMP_TAC[]]) in
  prove
   (`!k l (h:A->B) v m (fb:C ring) s w r p.
        field_extension (k,l) h /\ ring_char k = 0 /\
        algebraic_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> ring_char fb = p /\
            (!a. a IN v
                 ==> ?n. 0 < n /\ ring_pow fb (s a) (p EXP n) = s a)`,
    REPEAT GEN_TAC THEN INTRO_TAC "ext c0 al pr lo rp" THEN
    USE_THEN "lo" (fun th -> LABEL_TAC "vs"
     (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `fb:C ring`; `s:A->C`; `p:num`]
     VALUATION_LIES_OVER_RESIDUE_MAP_FROBENIUS_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`] lemma) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`]
       REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)]);;

(* ========================================================================= *)
(* 1. Pic0 OF THE RESIDUE CURVE IS DIVISIBLE.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a covering with one component over a field of characteristic 0 every  *)
(* class of Pic0 of the residue curve is an n-th power, n not 0: the         *)
(* specialization is onto and Pic0 of l is divisible. (No condition on the   *)
(* residue characteristic: n may be a multiple of it.)                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_RESIDUE_PIC0_DIVISIBLE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ring_char k = 0 /\ ~(n = 0)
     ==> !x. x IN group_carrier
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
             ==> ?y. y IN group_carrier
                           (curve_pic0
                             (subfield_generated fb (IMAGE s v),fb) I) /\
                     group_pow
                      (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                      y n = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov c0 nz" THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k,l) (h:A->B)`;
    `curve_pic0 (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
    `curve_chart_sp (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))`;
    `n:num`] GROUP_EPIMORPHISM_DIVISIBLE) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_CHART_SP_EPIMORPHISM);
    ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_DIVISIBLE_CHAR0 THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE COUNT OF THE n-TORSION OF Pic0 OF THE RESIDUE CURVE.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Residue characteristic p, every residue constant fixed by a positive      *)
(* power of the p-th power map (the residue constants are algebraic over     *)
(* the prime field), n not 0 in the residue field: at most n^(2 genus)       *)
(* classes of Pic0 of the residue curve are killed by n. This is             *)
(* CURVE_PIC0_TORSION_CARD_LE_CHARP for the residue curve; the divisibility  *)
(* that it asks is CURVE_CHART_RESIDUE_PIC0_DIVISIBLE.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_RESIDUE_TORSION_CARD_LE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm p n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ring_char k = 0 /\ prime p /\ ring_char fb = p /\
     (!a. a IN v ==> ?m. 0 < m /\ ring_pow fb (s a) (p EXP m) = s a) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> FINITE
          {x | x IN group_carrier
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
               group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                         x n =
               group_id
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
         CARD
          {x | x IN group_carrier
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
               group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                         x n =
               group_id
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
         n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov c0 pr cb fix nn" THEN
  SUBGOAL_THEN `~((p:num) divides n)` (LABEL_TAC "pn") THENL
   [USE_THEN "nn" MP_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    USE_THEN "cb" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PIC0_TORSION_CARD_LE_CHARP THEN
  EXISTS_TAC `p:num` THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    REWRITE_TAC[el 8 fs; el 9 fs] THEN
    REWRITE_TAC[MATCH_MP CURVE_ONE_COMPONENT_COVERING_RESIDUE_CURVE th]) THEN
  REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`ell:num`; `x:(C->bool)frag->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `ell:num`]
   CURVE_CHART_RESIDUE_PIC0_DIVISIBLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. WHAT THE COUNT GIVES.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let n be not 0 in the residue field and let at most n^(2 genus) classes   *)
(* of Pic0 of the residue curve be killed by n. Then (the field k having     *)
(* characteristic 0): the count in the form that CURVE_CHART_SP_TORSION_     *)
(* ISOMORPHISM asks; the specialization is an isomorphism of the n-torsion   *)
(* subgroups; every class of the residue curve killed by n is the            *)
(* specialization of a class killed by n; exactly n^(2 genus) classes of     *)
(* the residue curve are killed by n; the kernel of the specialization is    *)
(* uniquely n-divisible. (The antecedent holds in residue characteristic p   *)
(* by CURVE_CHART_RESIDUE_TORSION_CARD_LE, and in residue characteristic 0   *)
(* by CURVE_PIC0_TORSION_CARD_CHAR0 for the residue curve.)                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_TORSION_OF_COUNT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ring_char k = 0 /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I)
     ==> CARD
          {x | x IN group_carrier
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
               group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                         x n =
               group_id
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
         CARD
          {x | x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h)} /\
         group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
            {x | x IN group_carrier
                       (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
                 group_pow
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) x n =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)})
          (curve_chart_sp (dom,pm)) /\
         (!y. y IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        y n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
              ==> ?x. x IN group_carrier (curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_chart_sp (dom,pm) x = y) /\
         {x | x IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        x n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}
         HAS_SIZE
          n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I) /\
         (!x. x IN group_carrier (curve_pic0 (k,l) h) /\
              curve_chart_sp (dom,pm) x =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
              ==> ?!y. y IN group_carrier (curve_pic0 (k,l) h) /\
                       curve_chart_sp (dom,pm) y =
                       group_id
                        (curve_pic0
                          (subfield_generated fb (IMAGE s v),fb) I) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov c0 nn fin card" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fl" (el 1 fs) THEN LABEL_TAC "ffb" (el 6 fs) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th) THEN
    LABEL_TAC "ge" (MATCH_MP CURVE_ONE_COMPONENT_COVERING_GENUS th) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_CHART_SP_HOMOMORPHISM th)) THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "nz") THENL
   [DISCH_THEN(fun th -> USE_THEN "nn" MP_TAC THEN
      REWRITE_TAC[th; RING_OF_NUM_0]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_CARD_CHAR0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ge" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cj") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_SUBGROUP) THEN
  USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cg" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `n:num`] CURVE_PIC0_TORSION_SUBGROUP) THEN
  USE_THEN "ffb" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cgb" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MATCH_MP_TAC(TAUT
   `a /\ (a ==> b) /\ (b ==> c /\ d) /\ (c ==> e)
    ==> a /\ b /\ c /\ d /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cj" (fun th -> REWRITE_TAC
     [CONJUNCT2(REWRITE_RULE[HAS_SIZE] th)]) THEN
    USE_THEN "card" ACCEPT_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `n:num`]
     CURVE_CHART_SP_TORSION_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    USE_THEN "cg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cgb" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "img") THEN
    USE_THEN "cov" (fun th -> USE_THEN "nn" (fun nn -> LABEL_TAC "inj"
     (MATCH_MP CURVE_CHART_SP_TORSION_INJECTIVE (CONJ th nn)))) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:(C->bool)frag->bool` THEN STRIP_TAC THEN
      USE_THEN "img" (MP_TAC o SPEC `y:(C->bool)frag->bool` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      USE_THEN "img" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      USE_THEN "cj" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "lift") THEN
    MP_TAC(ISPECL
     [`curve_pic0 (k,l) (h:A->B)`;
      `curve_pic0 (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
      `curve_chart_sp (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))`;
      `n:num`] GROUP_HOMOMORPHISM_KERNEL_UNIQUELY_DIVISIBLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN USE_THEN "fl" ACCEPT_TAC;
      USE_THEN "hom" ACCEPT_TAC;
      X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PIC0_DIVISIBLE_CHAR0 THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
        `dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `x:(B->bool)frag->bool`; `n:num`] CURVE_CHART_SP_TORSION) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "lift" ACCEPT_TAC]]);;

(* ========================================================================= *)
(* 6. THE THEOREM FOR THE INSTANCES.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A covering with one component over a field k of characteristic 0 that is  *)
(* algebraic over its prime field, the valuation subring v lying over a      *)
(* prime p, and n prime to p: the residue field has characteristic p, n is   *)
(* not 0 in it, and the statements of sections 2 to 4 hold. (The clause on   *)
(* the residue constants is REGULAR_PROLONGATION_RESIDUE_FROBENIUS_FIXED.)   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_TORSION_OVER_PRIME = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm m p n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ring_char k = 0 /\
     algebraic_extension (subfield_generated k {},k) I /\
     prime p /\ valuation_lies_over k (v,m) p /\ ~(p divides n)
     ==> ring_char fb = p /\
         ~(ring_of_num fb n = ring_0 fb) /\
         FINITE
          {x | x IN group_carrier
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
               group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                         x n =
               group_id
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
         CARD
          {x | x IN group_carrier
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
               group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                         x n =
               group_id
                (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
         CARD
          {x | x IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h)} /\
         group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
            {x | x IN group_carrier
                       (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
                 group_pow
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) x n =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)})
          (curve_chart_sp (dom,pm)) /\
         (!y. y IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        y n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
              ==> ?x. x IN group_carrier (curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) x n =
                      group_id (curve_pic0 (k,l) h) /\
                      curve_chart_sp (dom,pm) x = y) /\
         {x | x IN group_carrier
                    (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
              group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                        x n =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)}
         HAS_SIZE
          n EXP (2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I) /\
         (!x. x IN group_carrier (curve_pic0 (k,l) h) /\
              curve_chart_sp (dom,pm) x =
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
              ==> ?!y. y IN group_carrier (curve_pic0 (k,l) h) /\
                       curve_chart_sp (dom,pm) y =
                       group_id
                        (curve_pic0
                          (subfield_generated fb (IMAGE s v),fb) I) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov c0 al pr lo pn" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "ext" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "rp" (el 5 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `m:A->bool`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `p:num`]
   REGULAR_PROLONGATION_RESIDUE_FROBENIUS_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cb") (LABEL_TAC "fix")) THEN
  SUBGOAL_THEN `~(ring_of_num fb n = ring_0 (fb:C ring))` (LABEL_TAC "nn")
  THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `p:num`; `n:num`]
   CURVE_CHART_RESIDUE_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `n:num`]
   CURVE_CHART_SP_TORSION_OF_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_one_count_saved_interface;;
type_invention_error := mg_cover_one_count_saved_tie;;
