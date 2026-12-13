(* ========================================================================= *)
(* Langlands-Tunnell at 3, cyclic base change for GL2 by the cuspidal simple *)
(* trace formula: the LEVEL RULES. A level (cbd_level k s U of               *)
(* FLT/cbd_defs.ml) is an open subgroup of the integral finite part of       *)
(* GL2 of the adeles that is the product of local groups at the primes of    *)
(* the finite set s and of the integral groups at the other primes.          *)
(*                                                                           *)
(* Statements (the level rules).                                             *)
(* K(M) is the principal level of the ideal M: adelic_principal_level k M    *)
(* INTER finite_adelic_gl_subgroup k.                                        *)
(*                                                                           *)
(* GPS_LEVEL_CONJUGATE   for g0 in the finite adelic group, integral outside *)
(*                       s: the intersection of a level with its conjugate   *)
(*                       {x | g0^-1 x g0 IN U} is a level for the same s,    *)
(*                       and the conjugate itself is one when it is          *)
(*                       integral. Membership in a level is a condition on   *)
(*                       the local components (STF_LEVEL_MEMBER_LOCAL of     *)
(*                       FLT/cbd_stf_testfn.ml), conjugation acts            *)
(*                       componentwise, and it is continuous.                *)
(* GPS_LEVEL_PRINCIPAL   K(M) is a level for every finite set s of nonzero   *)
(*                       primes that contains the primes containing M: an    *)
(*                       element of GL2 of the adeles lies in the principal  *)
(*                       level iff its finite part and the inverse of that   *)
(*                       are congruent to 1 modulo the ball of M, entrywise  *)
(*                       (GPSL_PRINCIPAL_ENTRIES); the ball is defined prime *)
(*                       by prime, and at a prime that does not contain M    *)
(*                       the condition is integrality.                       *)
(* GPS_PRINCIPAL_SAME    a level contains a principal level K(M) that is a   *)
(*                       level for the same s (all primes containing M are   *)
(*                       in s). By compactness: for a nonzero ideal j inside *)
(*                       all primes of s whose primes are in s, the K(j^n)   *)
(*                       are compact, closed and nested, and an element of   *)
(*                       all of them has the component 1 at the primes of s  *)
(*                       (an element of the completion whose n-th coset is   *)
(*                       0 for all n is 0), so it lies in the level by the   *)
(*                       sixth clause of cbd_level; the level is open in the *)
(*                       finite adelic group, hence some K(j^n) lies in it.  *)
(* GPS_PRINCIPAL, GPS_PRINCIPAL_LEVEL   corollaries of GPS_PRINCIPAL_SAME.   *)
(*                                                                           *)
(* All three level statements go through the criterion GPSL_LEVEL_INTRO: a   *)
(* subgroup that is open in the finite adelic group and consists of the      *)
(* integral elements whose components at the primes of s lie in given sets   *)
(* is a level.                                                               *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* The names GPSL_... are the auxiliary lemmas of this file. It uses the     *)
(* calculus of local components of FLT/cbd_gps_domain.ml                     *)
(* (GPSD_LOCAL_AT, GPSD_SND_RING_MATRIX) and the level lemmas of             *)
(* FLT/cbd_stf_testfn.ml (STF_LEVEL_FACTS, STF_LEVEL_MEMBER_LOCAL,           *)
(* STF_LEVEL_LOCAL_AT_INTEGRAL, STF_LEVEL_PRIMES,                            *)
(* FINITE_LEVEL_ZERO_CARRIER_LOCAL, STF_LOCAL_INTEGRAL_SET_SUBGROUP,         *)
(* INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER).                             *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

let cbd_gps_levels_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* before Autoformalization/fourier_transform.ml, which defines the constant *)
(* eta that adele_glhaar.ml uses as a variable), then the definitions.       *)
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
(* The other tree files of the needs block of FLT/cbd_gps_domain.ml, in      *)
(* its order (the adelic groups and levels, the slab domain, the Hecke       *)
(* operators).                                                               *)
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/idelemaxcompact.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspliftconv.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/heckeseams.ml";;
(* The calculus of local components (GPSD_LOCAL_AT, GPSD_SND_RING_MATRIX and *)
(* the other GPSD_ lemmas).                                                  *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* The level lemmas (STF_LEVEL_FACTS, STF_LEVEL_MEMBER_LOCAL, ...).          *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* IN_FINITE_ADELIC_GL_SUBGROUP_FST, RING_MATRIX_SWAP_SQ,                    *)
(* ADELIC_PRINCIPAL_LEVEL_SUBGROUP,                                          *)
(* COMPACT_IN_ADELIC_PRINCIPAL_LEVEL_FINITE_GL (loaded by the lines above    *)
(* already; named here because this file uses them).                         *)
type_invention_error := false;;
needs "FLT/convslabassembly.ml";;
type_invention_error := false;;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
needs "FLT/adelicprincipalunit.ml";;
type_invention_error := true;;

let cbd_gps_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of k:A ring, of the finite adeles of its ring of      *)
(* integers and of the completions at a prime (parsing only; removed at the  *)
(* end of the file).                                                         *)
new_type_abbrev("gpsl_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("gpsl_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("gpsl_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* General lemmas (no constant of FLT/cbd_defs.ml).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A nested sequence of compact closed sets whose intersection lies in an    *)
(* open set has a member inside that set.                                    *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_NEST_SUBSET_OPEN = prove
 (`!(top:A topology) (c:num->A->bool) u.
        (!n. compact_in top (c n)) /\ (!n. closed_in top (c n)) /\
        (!m n. m <= n ==> c n SUBSET c m) /\
        open_in top u /\ INTERS {c n | n IN (:num)} SUBSET u
        ==> ?n. c n SUBSET u`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?n. (c:num->A->bool) n SUBSET u` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  MP_TAC(ISPEC `IMAGE (\n. (c:num->A->bool) n DIFF u) (:num)`
   (CONJUNCT2(GEN_REWRITE_RULE I [COMPACT_IN_FIP]
     (SPEC `0` (ASSUME
       `!n. compact_in (top:A topology) ((c:num->A->bool) n)`))))) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> ((a /\ b ==> ~c) ==> F)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SIMP_TAC[CLOSED_IN_DIFF];
    REWRITE_TAC[FORALL_FINITE_SUBSET_IMAGE; SUBSET_UNIV] THEN
    X_GEN_TAC `t:num->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPEC `\n:num. n` o
      MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
    UNDISCH_TAC `!n. ~((c:num->A->bool) n SUBSET u)` THEN
    DISCH_THEN(MP_TAC o SPEC `b:num`) THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `x:A` THEN
    REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_IMAGE; IN_DIFF] THEN
    ASM_MESON_TAC[SUBSET; LE_0];
    UNDISCH_TAC `INTERS {(c:num->A->bool) n | n IN (:num)} SUBSET u` THEN
    REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; EXTENSION;
                NOT_IN_EMPTY; IN_INTER; IN_INTERS; FORALL_IN_IMAGE;
                IN_DIFF] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The elements whose conjugate by a given element lies in a subgroup form a *)
(* subgroup, and for an element a of a subgroup h the conjugate of x by a is *)
(* in h iff x is.                                                            *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_CONJUGATION_PREIMAGE = prove
 (`!(G:A group) a h.
        a IN group_carrier G /\ h subgroup_of G
        ==> {x | x IN group_carrier G /\ group_conjugation G a x IN h}
            subgroup_of G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `group_conjugation G (a:A)`; `h:A->bool`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION]);;

let IN_SUBGROUP_CONJUGATION_EQ = prove
 (`!(G:A group) h a x.
        h subgroup_of G /\ a IN h /\ x IN group_carrier G
        ==> (group_conjugation G a x IN h <=> x IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `a:A`; `x:A`] GROUP_CONJUGATION_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV];
    MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adic completion is separated: an element that lies in all powers of   *)
(* the extended ideal is 0 (its n-th coset is the zero coset for every n).   *)
(* Hence an element that lies, for every n, in the ideal generated by the    *)
(* image of a set inside the n-th power of the ideal is 0; the same for an   *)
(* element of the fraction ring.                                             *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_INTERS_IDEAL_POW = prove
 (`!(r:A ring) j z.
        ring_ideal r j /\
        (!n. z IN ideal_pow (adic_completion_ring r j)
                    (ideal_generated (adic_completion_ring r j)
                      (IMAGE (adic_completion_ring_map r j) j)) n)
        ==> z = ring_0(adic_completion_ring r j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADIC_COMPLETION_RING_EQ_0] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    ADIC_COMPLETION_IDEAL_POW_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:num->A->bool`) THEN ASM_SIMP_TAC[]);;

let ADIC_COMPLETION_RING_INTERS_IDEAL_GENERATED = prove
 (`!(r:A ring) j (jn:num->A->bool) z.
        ring_ideal r j /\
        (!n. jn n SUBSET ideal_pow r j n) /\
        (!n. z IN ideal_generated (adic_completion_ring r j)
                   (IMAGE (adic_completion_ring_map r j) (jn n)))
        ==> z = ring_0(adic_completion_ring r j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem"))) THEN
  MATCH_MP_TAC ADIC_COMPLETION_RING_INTERS_IDEAL_POW THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `adic_completion_ring r (j:A->bool)`;
    `adic_completion_ring_map r (j:A->bool)`; `j:A->bool`; `n:num`]
   IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
               RING_IDEAL_IMP_SUBSET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mem" (MP_TAC o SPEC `n:num`) THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
  ASM_REWRITE_TAC[]);;

let ADIC_COMPLETION_FRACTION_INTERS_IDEAL_GENERATED = prove
 (`!(r:A ring) j (jn:num->A->bool) y.
        ring_ideal r j /\
        (!n. jn n SUBSET ideal_pow r j n) /\
        (!n. y IN IMAGE (ring_fractionate (adic_completion_ring r j)
                          {a | ring_regular (adic_completion_ring r j) a})
                        (ideal_generated (adic_completion_ring r j)
                          (IMAGE (adic_completion_ring_map r j) (jn n))))
        ==> y = ring_0(fraction_ring(adic_completion_ring r j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem"))) THEN
  MP_TAC(ISPEC `adic_completion_ring r (j:A->bool)`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  USE_THEN "mem" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->A->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `z = ring_0(adic_completion_ring r (j:A->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ADIC_COMPLETION_RING_INTERS_IDEAL_GENERATED THEN
    EXISTS_TAC `jn:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "mem" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z:num->A->bool = w` SUBST1_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBSET;
                    SUBSET];
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0)]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many nonzero prime ideals of an integral domain have a nonzero   *)
(* ideal inside all of them (their intersection) such that every prime       *)
(* ideal containing it contains one of them; in a Dedekind domain such a     *)
(* prime is one of them.                                                     *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_FINITE_PRIMES_COMMON_IDEAL = prove
 (`!(r:A ring) s.
        integral_domain r /\ FINITE s /\
        (!p. p IN s ==> prime_ideal r p /\ ~(p = {ring_0 r}))
        ==> ?j. ring_ideal r j /\ ~(j = {ring_0 r}) /\
                (!p. p IN s ==> j SUBSET p) /\
                (!q. prime_ideal r q /\ j SUBSET q
                     ==> ?p. p IN s /\ p SUBSET q)`,
  GEN_TAC THEN
  ASM_CASES_TAC `integral_domain (r:A ring)` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC BINDER_CONV [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    EXISTS_TAC `ring_carrier r:A->bool` THEN
    REWRITE_TAC[RING_IDEAL_CARRIER] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM trivial_ring; TRIVIAL_RING_10;
                   INTEGRAL_DOMAIN_NONTRIVIAL];
      X_GEN_TAC `q:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (MP_TAC o MATCH_MP PRIME_IDEAL_IMP_PSUBSET) MP_TAC) THEN
      REWRITE_TAC[PSUBSET] THEN SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  EXISTS_TAC `j INTER p:A->bool` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_INTER];
    SUBGOAL_THEN `?a:A. a IN j /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] IN_RING_IDEAL_0) THEN
      UNDISCH_TAC `~(j = {ring_0 r:A})` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b:A. b IN p /\ ~(b = ring_0 r)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] IN_RING_IDEAL_0) THEN
      UNDISCH_TAC `~(p = {ring_0 r:A})` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; NOT_FORALL_THM] THEN
    EXISTS_TAC `ring_mul r (a:A) b` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL;
                 INTEGRAL_DOMAIN_MUL_EQ_0];
    REWRITE_TAC[INTER_SUBSET];
    ASM_MESON_TAC[SUBSET; IN_INTER];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(j:A->bool) SUBSET q` THENL
     [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    EXISTS_TAC `p:A->bool` THEN REWRITE_TAC[IN_INSERT] THEN
    UNDISCH_TAC `~((j:A->bool) SUBSET q)` THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (a:A) b IN q` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[IN_INTER; IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL];
      ALL_TAC] THEN
    UNDISCH_TAC `prime_ideal r (q:A->bool)` THEN
    REWRITE_TAC[prime_ideal] THEN ASM_MESON_TAC[]]);;

let DEDEKIND_FINITE_PRIMES_COMMON_IDEAL = prove
 (`!(r:A ring) s.
        dedekind_domain r /\ FINITE s /\
        (!p. p IN s ==> prime_ideal r p /\ ~(p = {ring_0 r}))
        ==> ?j. ring_ideal r j /\ ~(j = {ring_0 r}) /\
                (!p. p IN s ==> j SUBSET p) /\
                (!q. prime_ideal r q /\ j SUBSET q ==> q IN s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`]
    INTEGRAL_DOMAIN_FINITE_PRIMES_COMMON_IDEAL) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?p:A->bool. p IN s /\ p SUBSET q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal r (p:A->bool) /\ proper_ideal r (q:A->bool)`
  MP_TAC THENL
   [ASM_MESON_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL; PRIME_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[maximal_ideal; PSUBSET] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a matrix of GL_2 by the swap matrix [0 1; 1 0]: its      *)
(* entries are those of the matrix in the opposite order, it lies in GL_2,   *)
(* and its inverse is the conjugate of the inverse.                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SWAP_CONJ_INV = prove
 (`!(r:A ring) (m:A^2^2).
        m IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r
             (ring_matrix_mul r
               ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) m)
             (lambda i j. if i = j then ring_0 r else ring_1 r) =
            ring_mat2 (m$2$2) (m$2$1) (m$1$2) (m$1$1) /\
            ring_mat2 (m$2$2) (m$2$1) (m$1$2) (m$1$1) IN
            group_carrier(general_linear_group r) /\
            ring_matrix_inv r (ring_mat2 (m$2$2) (m$2$1) (m$1$2) (m$1$1)) =
            ring_mat2 ((ring_matrix_inv r m)$2$2) ((ring_matrix_inv r m)$2$1)
                      ((ring_matrix_inv r m)$1$2) ((ring_matrix_inv r m)$1$1)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r d a:A = ring_mul r a d /\
                ring_mul r c b:A = ring_mul r b c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2; RING_MATRIX_INV_MAT2;
               RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The ball of an ideal, the level one group and the principal level are     *)
(* monotone in the ideal.                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_IDEAL_BALL_MONO = prove
 (`!(r:A ring) (m:A->bool) (n:A->bool).
        m SUBSET n
        ==> finite_adele_ideal_ball r m SUBSET finite_adele_ideal_ball r n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[finite_adele_ideal_ball; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `s SUBSET t ==> (x:B) IN IMAGE (f:C->B) s ==> x IN IMAGE f t`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM_SIMP_TAC[IMAGE_SUBSET]);;

let FINITE_LEVEL_ONE_MONO = prove
 (`!(r:A ring) (m:A->bool) (n:A->bool).
        m SUBSET n ==> finite_level_one r m SUBSET finite_level_one r n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `r:A ring` o
    MATCH_MP FINITE_ADELE_IDEAL_BALL_MONO) THEN
  REWRITE_TAC[SUBSET; finite_level_one; finite_level_one_matrix;
              finite_level_zero_matrix; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let ADELIC_PRINCIPAL_LEVEL_MONO = prove
 (`!(k:A ring) (m:A->bool) (n:A->bool).
        m SUBSET n
        ==> adelic_principal_level k m SUBSET adelic_principal_level k n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_integers (k:A ring)` o
    MATCH_MP FINITE_LEVEL_ONE_MONO) THEN
  REWRITE_TAC[SUBSET; adelic_principal_level; adelic_level_one;
              IN_ELIM_THM] THEN
  SMT_TAC[]);;

(* ========================================================================= *)
(* Local components and levels.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component at a nonzero prime is a homomorphism from GL2 of the adeles *)
(* to GL2 of the completion; an element of the finite adelic group is the    *)
(* embedding of its finite part.                                             *)
(* ------------------------------------------------------------------------- *)

let GPSL_LOCAL_AT_HOMOMORPHISM = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> group_homomorphism
             (general_linear_group(adele_ring k),
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_at k p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p =
    (ring_matrix_map (\a:gpsl_fa. a p):gpsl_fa^2^2->gpsl_lf^2^2) o
    (ring_matrix_map SND:gpsl_ad^2^2->gpsl_fa^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GPSD_LOCAL_AT]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
    :(gpsl_fa^2^2)group` THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

let GPSL_LOCAL_AT_CLAUSES = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p x IN
                     group_carrier(general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))) /\
            local_at k p (group_id(general_linear_group(adele_ring k))) =
            group_id(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
            (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p
                      (group_inv (general_linear_group(adele_ring k)) x) =
                     group_inv (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))
                      (local_at k p x)) /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN group_carrier(general_linear_group(adele_ring k))
                   ==> local_at k p
                        (group_mul (general_linear_group(adele_ring k)) x y) =
                       group_mul (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p)))
                        (local_at k p x) (local_at k p y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GPSL_LOCAL_AT_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let GPSL_FINITE_ELEMENT = prove
 (`!(k:A ring) (x:gpsl_ad^2^2).
        x IN finite_adelic_gl_subgroup k
        ==> x IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map SND x IN
            group_carrier(general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            finite_gl_embedding k (ring_matrix_map SND x) = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:gpsl_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN
    SIMP_TAC[IN_FINITE_ADELIC_GL_SUBGROUP_FST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_ADELIC_GL_SUBGROUP_FST]) THEN
  SIMP_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

(* ------------------------------------------------------------------------- *)
(* Membership by local components: an element of the finite adelic group is  *)
(* integral iff its components are, and it lies in a level iff its           *)
(* components outside the bad set are integral and those at the bad set lie  *)
(* in the local images of the level (STF_LEVEL_MEMBER_LOCAL in terms of      *)
(* local_at). A level lies in the integral finite adelic group.              *)
(* ------------------------------------------------------------------------- *)

let GPSL_LEVEL_ZERO_LOCAL = prove
 (`!(k:A ring) (x:gpsl_ad^2^2).
        x IN finite_adelic_gl_subgroup k
        ==> (x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) <=>
             !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                 ==> local_at k p x IN local_integral_set k p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GPSL_FINITE_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`]
   FINITE_LEVEL_ZERO_CARRIER_LOCAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`]
   FINITE_GL_EMBEDDING_ADELIC_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA;
              GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT); RING_OF_INTEGERS]);;

let GPSL_LEVEL_MEMBER = prove
 (`!(k:A ring) s U (x:gpsl_ad^2^2).
        cbd_level k s U /\ x IN finite_adelic_gl_subgroup k
        ==> (x IN U <=>
             (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  ~(p IN s)
                  ==> local_at k p x IN local_integral_set k p) /\
             (!p. p IN s ==> local_at k p x IN IMAGE (local_at k p) U))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o MATCH_MP GPSL_FINITE_ELEMENT)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`]
   STF_LEVEL_MEMBER_LOCAL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA;
                  GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT); RING_OF_INTEGERS]);;

let GPSL_LEVEL_SUBSET = prove
 (`!(k:A ring) s (U:gpsl_ad^2^2->bool).
        cbd_level k s U
        ==> U SUBSET finite_adelic_gl_subgroup k /\
            U SUBSET adelic_level_zero k (ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP STF_LEVEL_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; adelic_level_zero; IN_ELIM_THM;
              GSYM ring_matrix_map] THEN
  ASM_MESON_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A criterion for levels: a subgroup that is open in the finite adelic      *)
(* group and consists of the integral elements whose components at the       *)
(* primes of s lie in given sets is a level (the other clauses of cbd_level  *)
(* follow: the sixth one because the component of 1 is 1).                   *)
(* ------------------------------------------------------------------------- *)

let GPSL_LEVEL_INTRO = prove
 (`!(k:A ring) s (lev:gpsl_ad^2^2->bool) (Up:(A->bool)->gpsl_lf^2^2->bool).
        FINITE s /\
        (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k})) /\
        lev subgroup_of general_linear_group(adele_ring k) /\
        open_in (subtopology
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  (finite_adelic_gl_subgroup k)) lev /\
        (!x. x IN lev <=>
             x IN finite_adelic_gl_subgroup k /\
             x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
             !p. p IN s ==> local_at k p x IN Up p)
        ==> cbd_level k s lev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_level] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[is_integral_level; GSYM ring_matrix_map] THEN
    X_GEN_TAC `x:gpsl_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_FINITE_ADELIC_GL_SUBGROUP_FST; adelic_level_zero;
                IN_ELIM_THM; GSYM ring_matrix_map] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:gpsl_ad^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(gpsl_ad^2^2)group`;
      `lev:gpsl_ad^2^2->bool`] IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[GPSL_LOCAL_AT_CLAUSES];
    EXISTS_TAC `Up:(A->bool)->gpsl_lf^2^2->bool` THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ========================================================================= *)
(* GPS_LEVEL_CONJUGATE: the conjugate of a level by an element of the finite *)
(* adelic group that is integral outside the bad set.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two facts on conjugation by an element (SUBGROUP_OF_CONJUGATION_      *)
(* PREIMAGE and IN_SUBGROUP_CONJUGATION_EQ above) for the conjugate written  *)
(* with products, a^-1 x a, as in GPS_LEVEL_CONJUGATE.                       *)
(* ------------------------------------------------------------------------- *)

let GPSL_CONJUGATE_SUBGROUP = prove
 (`!(G:A group) a h.
        a IN group_carrier G /\ h subgroup_of G
        ==> {x | x IN group_carrier G /\
                 group_mul G (group_mul G (group_inv G a) x) a IN h}
            subgroup_of G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `group_inv G (a:A)`; `h:A->bool`]
    SUBGROUP_OF_CONJUGATION_PREIMAGE) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; group_conjugation] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_INV]);;

let GPSL_CONJUGATE_IN_EQ = prove
 (`!(G:A group) h a x.
        h subgroup_of G /\ a IN h /\ x IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G a) x) a IN h <=> x IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `group_inv G (a:A)`; `x:A`]
    IN_SUBGROUP_CONJUGATION_EQ) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_conjugation] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate {x | g0^-1 x g0 IN U} of a set that is open in the finite   *)
(* adelic group is open in it (conjugation is continuous on GL2 of the       *)
(* adeles and keeps the finite adelic group).                                *)
(* ------------------------------------------------------------------------- *)

let GPSL_CONJUGATE_OPEN = prove
 (`!(k:A ring) (U:gpsl_ad^2^2->bool) g0.
        number_field k /\ g0 IN finite_adelic_gl_subgroup k /\
        open_in (subtopology
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  (finite_adelic_gl_subgroup k)) U
        ==> open_in (subtopology
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k))
                      (finite_adelic_gl_subgroup k))
              {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
                   group_mul (general_linear_group(adele_ring k))
                     (group_mul (general_linear_group(adele_ring k))
                        (group_inv (general_linear_group(adele_ring k)) g0) x)
                     g0 IN U}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:gpsl_ad^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] FINITE_ADELIC_GL_SUBGROUP)) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(gpsl_ad^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(gpsl_ad^2^2)topology` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(g0:gpsl_ad^2^2) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G (g0:gpsl_ad^2^2) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  EXISTS_TAC
   `{x:gpsl_ad^2^2 | x IN topspace top /\
                     group_mul G (group_mul G (group_inv G g0) x) g0
                     IN t}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:gpsl_ad^2^2. group_mul G (group_mul G (group_inv G g0) x) g0`;
      `top:(gpsl_ad^2^2)topology`; `top:(gpsl_ad^2^2)topology`;
      `t:gpsl_ad^2^2->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:gpsl_ad^2^2` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
    ASM_CASES_TAC `(x:gpsl_ad^2^2) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:(gpsl_ad^2^2)group`;
      `finite_adelic_gl_subgroup (k:A ring):gpsl_ad^2^2->bool`;
      `g0:gpsl_ad^2^2`; `x:gpsl_ad^2^2`] GPSL_CONJUGATE_IN_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Membership of a conjugate g0^-1 x g0 in a level, for x in the finite      *)
(* adelic group and g0 integral outside the bad set: the components of x     *)
(* outside the bad set are integral and the conjugates of its components at  *)
(* the bad set lie in the local images of the level.                         *)
(* ------------------------------------------------------------------------- *)

let GPSL_CONJUGATE_MEMBER = prove
 (`!(k:A ring) s U g0 (x:gpsl_ad^2^2).
        cbd_level k s U /\ g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p) /\
        x IN finite_adelic_gl_subgroup k
        ==> (group_mul (general_linear_group(adele_ring k))
               (group_mul (general_linear_group(adele_ring k))
                  (group_inv (general_linear_group(adele_ring k)) g0) x)
               g0 IN U <=>
             (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  ~(p IN s)
                  ==> local_at k p x IN local_integral_set k p) /\
             (!p. p IN s
                  ==> group_mul (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)))
                       (group_mul (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p)))
                         (group_inv (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                           (local_at k p g0))
                         (local_at k p x))
                       (local_at k p g0) IN IMAGE (local_at k p) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] FINITE_ADELIC_GL_SUBGROUP)) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(gpsl_ad^2^2)group` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(g0:gpsl_ad^2^2) IN group_carrier G /\ (x:gpsl_ad^2^2) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G (g0:gpsl_ad^2^2) IN group_carrier G /\
    group_mul G (group_inv G g0) (x:gpsl_ad^2^2) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_inv G g0) x) (g0:gpsl_ad^2^2) IN
    finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
    `group_mul G (group_mul G (group_inv G g0) x) (g0:gpsl_ad^2^2)`]
   GPSL_LEVEL_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)})
        ==> local_at k p
             (group_mul G (group_mul G (group_inv G g0) x)
                        (g0:gpsl_ad^2^2)) =
            group_mul (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
               (group_inv (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                 (local_at k p g0))
               (local_at k p x))
             (local_at k p g0) /\
            local_at k p g0 IN
            group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
            local_at k p x IN
            group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] GPSL_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  BINOP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!p:B. a p ==> (b p <=> c p))
    ==> ((!p. a p ==> b p) <=> (!p. a p ==> c p))`) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
   [USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC GPSL_CONJUGATE_IN_EQ THEN
    ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`; `p:A->bool`]
     STF_LEVEL_PRIMES) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The intersection of a level with its conjugate is a level for the same    *)
(* bad set: the local group at p in s is the set of the y in the local image *)
(* of the level whose conjugate by the component of g0 is in it too.         *)
(* ------------------------------------------------------------------------- *)

let GPSL_LEVEL_CONJUGATE_INTER = prove
 (`!(k:A ring) s (U:gpsl_ad^2^2->bool) g0.
        number_field k /\ cbd_level k s U /\
        g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p)
        ==> cbd_level k s
             (U INTER
              {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
                   group_mul (general_linear_group(adele_ring k))
                     (group_mul (general_linear_group(adele_ring k))
                        (group_inv (general_linear_group(adele_ring k)) g0) x)
                     g0 IN U})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSL_LEVEL_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 2 ths) THEN
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths)) THEN
  MATCH_MP_TAC GPSL_LEVEL_INTRO THEN
  EXISTS_TAC
   `\p:A->bool.
       {y:gpsl_lf^2^2 |
        y IN IMAGE (local_at (k:A ring) p) (U:gpsl_ad^2^2->bool) /\
        group_mul (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (group_mul (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (group_inv (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_at k p g0))
           y)
         (local_at k p g0) IN IMAGE (local_at k p) U}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GPSL_CONJUGATE_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[GPSL_FINITE_ELEMENT];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GPSL_CONJUGATE_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:gpsl_ad^2^2` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(x:gpsl_ad^2^2) IN finite_adelic_gl_subgroup k` THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
    `x:gpsl_ad^2^2`] GPSL_LEVEL_MEMBER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
    `g0:gpsl_ad^2^2`; `x:gpsl_ad^2^2`] GPSL_CONJUGATE_MEMBER) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:gpsl_ad^2^2`] GPSL_LEVEL_ZERO_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(x:gpsl_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[GPSL_FINITE_ELEMENT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p y. p IN s /\
          y IN IMAGE (local_at (k:A ring) p) (U:gpsl_ad^2^2->bool)
          ==> y IN local_integral_set k p`
  MP_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[REWRITE_RULE[RING_OF_INTEGERS]
      STF_LEVEL_LOCAL_AT_INTEGRAL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!p. p IN s
        ==> prime_ideal (ring_of_integers (k:A ring)) p /\
            ~(p = {ring_0 k})` THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a level is a level for the same bad set when it is       *)
(* integral: the local group at p in s is the set of the y whose conjugate   *)
(* by the component of g0 is in the local image of the level.                *)
(* ------------------------------------------------------------------------- *)

let GPSL_LEVEL_CONJUGATE_INTEGRAL = prove
 (`!(k:A ring) s (U:gpsl_ad^2^2->bool) g0.
        number_field k /\ cbd_level k s U /\
        g0 IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             ~(p IN s)
             ==> local_at k p g0 IN local_integral_set k p) /\
        is_integral_level k
          {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               group_mul (general_linear_group(adele_ring k))
                 (group_mul (general_linear_group(adele_ring k))
                    (group_inv (general_linear_group(adele_ring k)) g0) x)
                 g0 IN U}
        ==> cbd_level k s
             {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
                  group_mul (general_linear_group(adele_ring k))
                    (group_mul (general_linear_group(adele_ring k))
                       (group_inv (general_linear_group(adele_ring k)) g0) x)
                    g0 IN U}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:gpsl_ad^2^2.
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        group_mul (general_linear_group(adele_ring k))
          (group_mul (general_linear_group(adele_ring k))
             (group_inv (general_linear_group(adele_ring k)) g0) x)
          g0 IN (U:gpsl_ad^2^2->bool)
        ==> x IN finite_adelic_gl_subgroup k /\
            x IN adelic_level_zero k (ring_carrier(ring_of_integers k))`
  (LABEL_TAC "int") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_integral_level]) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM ring_matrix_map;
                IN_FINITE_ADELIC_GL_SUBGROUP_FST; adelic_level_zero] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 2 ths) THEN
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths)) THEN
  MATCH_MP_TAC GPSL_LEVEL_INTRO THEN
  EXISTS_TAC
   `\p:A->bool.
       {y:gpsl_lf^2^2 |
        group_mul (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (group_mul (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (group_inv (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_at (k:A ring) p g0))
           y)
         (local_at k p g0) IN
        IMAGE (local_at k p) (U:gpsl_ad^2^2->bool)}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSL_CONJUGATE_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GPSL_FINITE_ELEMENT];
    MATCH_MP_TAC GPSL_CONJUGATE_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:gpsl_ad^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [USE_THEN "int" (MP_TAC o SPEC `x:gpsl_ad^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
      `g0:gpsl_ad^2^2`; `x:gpsl_ad^2^2`] GPSL_CONJUGATE_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:gpsl_ad^2^2->bool`;
      `g0:gpsl_ad^2^2`; `x:gpsl_ad^2^2`] GPSL_CONJUGATE_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GPSL_FINITE_ELEMENT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:gpsl_ad^2^2`] GPSL_LEVEL_ZERO_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_LEVEL_CONJUGATE (the conjugate written with ring_matrix_mul).         *)
(* ------------------------------------------------------------------------- *)

let GPS_LEVEL_CONJUGATE = prove
 (`!(k:A ring) s U g0.
     number_field k /\ cbd_level k s U /\
     g0 IN finite_adelic_gl_subgroup k /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s)
          ==> local_at k p g0 IN local_integral_set k p)
     ==> cbd_level k s
           (U INTER
            {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) g0) x)
                 g0 IN U}) /\
         (is_integral_level k
            {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) g0) x)
                 g0 IN U}
          ==> cbd_level k s
                {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) g0) x)
                 g0 IN U})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSL_LEVEL_CONJUGATE_INTER THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC GPSL_LEVEL_CONJUGATE_INTEGRAL THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* GPS_LEVEL_PRINCIPAL: a principal level is a level.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The principal level by entries. A matrix of finite adeles and its         *)
(* conjugate by the swap matrix are both level one matrices iff the matrix   *)
(* is integral and congruent to 1 modulo the ball of the ideal, entrywise;   *)
(* an element of GL2 of the adeles lies in the principal level iff its       *)
(* finite part and the inverse of that have this property.                   *)
(* ------------------------------------------------------------------------- *)

let GPSL_LEVEL_ONE_MATRIX_SWAP = prove
 (`!(r:A ring) (n:A->bool) (c:gpsl_fa^2^2).
        ring_matrix (finite_adele_ring r) c
        ==> (finite_level_one_matrix r n c /\
             finite_level_one_matrix r n
               (ring_mat2 (c$2$2) (c$2$1) (c$1$2) (c$1$1)) <=>
             !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> c$i$j IN integral_finite_adeles r /\
                       ring_sub (finite_adele_ring r) (c$i$j)
                         ((ring_matrix_1 (finite_adele_ring r)
                           :gpsl_fa^2^2)$i$j)
                       IN finite_adele_ideal_ball r n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[ADELICGL2_LEVEL_MAT2; FORALL_1_2_2; RING_MATRIX_1_MAT2;
              RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN CONV_TAC TAUT);;

let GPSL_PRINCIPAL_ENTRIES = prove
 (`!(k:A ring) (n:A->bool) (x:gpsl_ad^2^2).
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> (x IN adelic_principal_level k n <=>
             (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> (ring_matrix_map SND x:gpsl_fa^2^2)$i$j IN
                        integral_finite_adeles (ring_of_integers k) /\
                        ring_sub (finite_adele_ring(ring_of_integers k))
                          ((ring_matrix_map SND x:gpsl_fa^2^2)$i$j)
                          ((ring_matrix_1
                             (finite_adele_ring(ring_of_integers k))
                            :gpsl_fa^2^2)$i$j)
                        IN finite_adele_ideal_ball (ring_of_integers k) n) /\
             (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> (ring_matrix_inv
                          (finite_adele_ring(ring_of_integers k))
                          (ring_matrix_map SND x:gpsl_fa^2^2))$i$j IN
                        integral_finite_adeles (ring_of_integers k) /\
                        ring_sub (finite_adele_ring(ring_of_integers k))
                          ((ring_matrix_inv
                             (finite_adele_ring(ring_of_integers k))
                             (ring_matrix_map SND x:gpsl_fa^2^2))$i$j)
                          ((ring_matrix_1
                             (finite_adele_ring(ring_of_integers k))
                            :gpsl_fa^2^2)$i$j)
                        IN finite_adele_ideal_ball (ring_of_integers k) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:gpsl_ad^2^2`] GPSD_SND_RING_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELICGL2_SND_GL) THEN
  MP_TAC(ISPEC `adele_ring (k:A ring)` RING_MATRIX_SWAP_SQ) THEN
  ABBREV_TAC
   `w:gpsl_ad^2^2 =
    lambda i j. if i = j then ring_0 (adele_ring (k:A ring))
                else ring_1 (adele_ring k)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (w:gpsl_ad^2^2)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GPSD_SND_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map SND (w:gpsl_ad^2^2) =
    ((lambda i j. if i = j
                  then ring_0 (finite_adele_ring(ring_of_integers (k:A ring)))
                  else ring_1 (finite_adele_ring(ring_of_integers k)))
     :gpsl_fa^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) w x)
                    (w:gpsl_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:gpsl_ad^2^2) IN adelic_principal_level k n <=>
    (ring_matrix_map SND x:gpsl_fa^2^2) IN
    finite_level_one (ring_of_integers k) n /\
    ring_matrix_mul (finite_adele_ring(ring_of_integers k))
     (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
       ((lambda i j.
            if i = j
            then ring_0 (finite_adele_ring(ring_of_integers (k:A ring)))
            else ring_1 (finite_adele_ring(ring_of_integers k)))
        :gpsl_fa^2^2)
       (ring_matrix_map SND x))
     (lambda i j. if i = j
                  then ring_0 (finite_adele_ring(ring_of_integers k))
                  else ring_1 (finite_adele_ring(ring_of_integers k)))
    IN finite_level_one (ring_of_integers k) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[adelic_principal_level; adelic_level_one; IN_ELIM_THM;
                GSYM ring_matrix_map] THEN
    ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; RING_MATRIX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`]
   RING_MATRIX_SWAP_CONJ_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_level_one; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `n:A->bool`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`]
   GPSL_LEVEL_ONE_MATRIX_SWAP) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `n:A->bool`;
    `ring_matrix_inv (finite_adele_ring(ring_of_integers (k:A ring)))
       (ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2)`]
   GPSL_LEVEL_ONE_MATRIX_SWAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a prime q of an entry minus the entry of 1, and the local   *)
(* consequence of membership in the principal level: the component at q is   *)
(* congruent to 1 modulo the ideal generated by the level in the completion. *)
(* ------------------------------------------------------------------------- *)

let GPSL_ENTRY_EVAL = prove
 (`!(k:A ring) q (c:gpsl_fa^2^2) i j.
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ring_matrix (finite_adele_ring(ring_of_integers k)) c /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (ring_sub (finite_adele_ring(ring_of_integers k)) (c$i$j)
               ((ring_matrix_1 (finite_adele_ring(ring_of_integers k))
                 :gpsl_fa^2^2)$i$j)) q =
            ring_sub
              (fraction_ring(adic_completion_ring (ring_of_integers k) q))
              ((ring_matrix_map (\a:gpsl_fa. a q) c:gpsl_lf^2^2)$i$j)
              ((ring_matrix_1
                 (fraction_ring(adic_completion_ring (ring_of_integers k) q))
                :gpsl_lf^2^2)$i$j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:gpsl_fa^2^2)$i$j IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    (ring_matrix_1 (finite_adele_ring(ring_of_integers k)):gpsl_fa^2^2)$i$j IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_COMPONENT_2 THEN
    ASM_REWRITE_TAC[RING_MATRIX_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(c:gpsl_fa^2^2)$i$j`;
    `(ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring)))
      :gpsl_fa^2^2)$i$j`] o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2] THEN
    COND_CASES_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_1 th);
      REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_0 th)])]);;

let GPSL_PRINCIPAL_LOCAL = prove
 (`!(k:A ring) (n:A->bool) (x:gpsl_ad^2^2) q i j.
        x IN adelic_principal_level k n /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> ring_sub
              (fraction_ring(adic_completion_ring (ring_of_integers k) q))
              ((local_at k q x)$i$j)
              ((ring_matrix_1
                 (fraction_ring(adic_completion_ring (ring_of_integers k) q))
                :gpsl_lf^2^2)$i$j)
            IN IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) q) a})
                     (ideal_generated
                       (adic_completion_ring (ring_of_integers k) q)
                       (IMAGE (adic_completion_ring_map (ring_of_integers k) q)
                              n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:gpsl_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:A->bool`]
      ADELIC_PRINCIPAL_LEVEL_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`; `x:gpsl_ad^2^2`]
    GPSL_PRINCIPAL_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:A->bool`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`; `i:num`; `j:num`]
   GPSL_ENTRY_EVAL) THEN
  ASM_SIMP_TAC[GPSD_SND_RING_MATRIX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GPSD_LOCAL_AT]);;

(* ------------------------------------------------------------------------- *)
(* The ball of an ideal is defined prime by prime, and at a prime that does  *)
(* not contain the ideal the condition is integrality. Hence an integral     *)
(* finite adele whose components at the primes containing the ideal lie in   *)
(* the local ideals is in the ball; and an integral matrix whose components  *)
(* at these primes agree with those of elements of the principal level is    *)
(* congruent to 1 modulo the ball. The principal level is integral.          *)
(* ------------------------------------------------------------------------- *)

let GPSL_BALL_TRANSFER = prove
 (`!(k:A ring) (n:A->bool) (z:gpsl_fa).
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        z IN integral_finite_adeles (ring_of_integers k) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             n SUBSET q
             ==> z q IN
                 IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) q)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) q)
                               a})
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) q)
                         (IMAGE
                           (adic_completion_ring_map (ring_of_integers k) q)
                           n)))
        ==> z IN finite_adele_ideal_ball (ring_of_integers k) n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(n:A->bool) SUBSET q` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`; `n:A->bool`]
    DEDEKIND_ADIC_COMPLETION_COPRIME_IDEAL) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `(z:gpsl_fa) IN integral_finite_adeles (ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let GPSL_PRINCIPAL_TRANSFER = prove
 (`!(k:A ring) (n:A->bool) (x:gpsl_ad^2^2).
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> (ring_matrix_map SND x:gpsl_fa^2^2)$i$j IN
                   integral_finite_adeles (ring_of_integers k)) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             n SUBSET q
             ==> ?h. h IN adelic_principal_level k n /\
                     local_at k q h = local_at k q x)
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> (ring_matrix_map SND x:gpsl_fa^2^2)$i$j IN
                      integral_finite_adeles (ring_of_integers k) /\
                      ring_sub (finite_adele_ring(ring_of_integers k))
                        ((ring_matrix_map SND x:gpsl_fa^2^2)$i$j)
                        ((ring_matrix_1
                           (finite_adele_ring(ring_of_integers k))
                          :gpsl_fa^2^2)$i$j)
                      IN finite_adele_ideal_ball (ring_of_integers k) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC GPSL_BALL_TRANSFER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2] THEN
    COND_CASES_TAC THEN
    SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:gpsl_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:A->bool`;
    `ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2`; `i:num`; `j:num`]
   GPSL_ENTRY_EVAL) THEN
  ASM_SIMP_TAC[GPSD_SND_RING_MATRIX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:A->bool`; `h:gpsl_ad^2^2`; `q:A->bool`; `i:num`; `j:num`]
   GPSL_PRINCIPAL_LOCAL) THEN
  ASM_REWRITE_TAC[]);;

let GPSL_PRINCIPAL_SUBSET_LEVEL_ZERO = prove
 (`!(k:A ring) (n:A->bool).
        adelic_principal_level k n SUBSET
        adelic_level_zero k (ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; adelic_principal_level; adelic_level_one;
              adelic_level_zero; IN_ELIM_THM; finite_level_one;
              finite_level_zero; finite_level_one_matrix;
              finite_level_zero_matrix] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER THEN
  ASM_SIMP_TAC[ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Membership in the principal level by local components: an integral        *)
(* element of the finite adelic group whose components at the primes         *)
(* containing the ideal agree with those of elements of the principal level  *)
(* lies in it (GPSL_PRINCIPAL_TRANSFER for the element and for its inverse). *)
(* ------------------------------------------------------------------------- *)

let GPSL_PRINCIPAL_MEMBER = prove
 (`!(k:A ring) (n:A->bool) (x:gpsl_ad^2^2).
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        x IN finite_adelic_gl_subgroup k /\
        x IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             n SUBSET q
             ==> ?h. h IN adelic_principal_level k n /\
                     local_at k q h = local_at k q x)
        ==> x IN adelic_principal_level k n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP GPSL_FINITE_ELEMENT)
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "loc"))))) THEN
  REWRITE_TAC[adelic_level_zero; IN_ELIM_THM; GSYM ring_matrix_map;
              finite_level_zero; finite_level_zero_matrix] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`; `x:gpsl_ad^2^2`]
    GPSL_PRINCIPAL_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GPSL_PRINCIPAL_TRANSFER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_matrix_map SND (x:gpsl_ad^2^2):gpsl_fa^2^2) =
    ring_matrix_map SND (ring_matrix_inv (adele_ring k) x)`
  SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
    CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC GPSL_PRINCIPAL_TRANSFER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:gpsl_ad^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_inv (adele_ring (k:A ring)) (h:gpsl_ad^2^2)` THEN
  REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`] ADELIC_PRINCIPAL_LEVEL_SUBGROUP) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:gpsl_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] GPSL_LOCAL_AT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[el 2 (CONJUNCTS th)]));;

(* ------------------------------------------------------------------------- *)
(* GPS_LEVEL_PRINCIPAL: the principal                                        *)
(* level of a nonzero ideal M is a level for every finite set s of nonzero   *)
(* primes that contains the primes containing M. The local group at p in s   *)
(* is the local image of the principal level.                                *)
(* ------------------------------------------------------------------------- *)

let GPS_LEVEL_PRINCIPAL = prove
 (`!(k:A ring) M s.
     number_field k /\ ring_ideal (ring_of_integers k) M /\
     ~(M = {ring_0 k}) /\
     FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          M SUBSET p
          ==> p IN s)
     ==> cbd_level k s
           (adelic_principal_level k M INTER finite_adelic_gl_subgroup k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GPSL_LEVEL_INTRO THEN
  EXISTS_TAC
   `\p:A->bool.
       IMAGE (local_at (k:A ring) p)
             (adelic_principal_level k M INTER
              finite_adelic_gl_subgroup k)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[ADELIC_PRINCIPAL_LEVEL_SUBGROUP; FINITE_ADELIC_GL_SUBGROUP];
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `adelic_principal_level (k:A ring) M` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_ADELIC_PRINCIPAL_LEVEL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `x:gpsl_ad^2^2` THEN REWRITE_TAC[IN_INTER] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GPSL_PRINCIPAL_SUBSET_LEVEL_ZERO; SUBSET];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `x:gpsl_ad^2^2` THEN ASM_REWRITE_TAC[IN_INTER]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GPSL_PRINCIPAL_MEMBER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:A->bool) IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `!p. p IN s
        ==> local_at (k:A ring) p (x:gpsl_ad^2^2) IN
            IMAGE (local_at k p)
                  (adelic_principal_level k M INTER
                   finite_adelic_gl_subgroup k)` THEN
  DISCH_THEN(MP_TAC o SPEC `q:A->bool`) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_INTER] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* GPS_PRINCIPAL_SAME: a level contains a principal level that is a level    *)
(* for the same bad set; GPS_PRINCIPAL and GPS_PRINCIPAL_LEVEL.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of the principal levels of ideals jn n inside the n-th powers  *)
(* of a nonzero prime p, for all n, has the component 1 at p: each entry of  *)
(* the component minus the entry of 1 lies in the ideal generated by jn n in *)
(* the completion, for all n, hence is 0.                                    *)
(* ------------------------------------------------------------------------- *)

let GPSL_PRINCIPAL_INTERS_TRIVIAL = prove
 (`!(k:A ring) (jn:num->A->bool) p (x:gpsl_ad^2^2).
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        (!n. jn n SUBSET ideal_pow (ring_of_integers k) p n) /\
        (!n. x IN adelic_principal_level k (jn n))
        ==> local_at k p x =
            group_id(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  SUBGOAL_THEN
   `(x:gpsl_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(jn:num->A->bool) 0`]
      ADELIC_PRINCIPAL_LEVEL_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] GPSL_LOCAL_AT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:gpsl_ad^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `(local_at (k:A ring) p (x:gpsl_ad^2^2))$i$j`;
    `(ring_matrix_1
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
      :gpsl_lf^2^2)$i$j`] RING_SUB_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_COMPONENT_2 THEN
    ASM_REWRITE_TAC[RING_MATRIX_1];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ADIC_COMPLETION_FRACTION_INTERS_IDEAL_GENERATED THEN
  EXISTS_TAC `jn:num->A->bool` THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  X_GEN_TAC `n:num` THEN MATCH_MP_TAC GPSL_PRINCIPAL_LOCAL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GPS_PRINCIPAL_SAME. For a nonzero                                         *)
(* ideal j inside all primes of s whose primes are in s, the principal       *)
(* levels of the powers of j are compact, closed and nested, and their       *)
(* intersection lies in the level (sixth clause of cbd_level); the level is  *)
(* the trace on the finite adelic group of an open set t, so one of them     *)
(* lies in t (COMPACT_IN_NEST_SUBSET_OPEN), hence in the level.              *)
(* ------------------------------------------------------------------------- *)

let GPS_PRINCIPAL_SAME = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U
     ==> ?M. ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k}) /\
             (!p. prime_ideal (ring_of_integers k) p /\
                  ~(p = {ring_0 k}) /\ M SUBSET p
                  ==> p IN s) /\
             cbd_level k s
               (adelic_principal_level k M INTER
                finite_adelic_gl_subgroup k) /\
             (adelic_principal_level k M INTER finite_adelic_gl_subgroup k)
             SUBSET U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY] (el 2 ths)) THEN
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    LABEL_TAC "six" (el 5 ths)) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsl_ad^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      LABEL_TAC "tu" (MATCH_MP (SET_RULE
       `u = t INTER w ==> !x:B. x IN t /\ x IN w ==> x IN u`) th) THEN
      LABEL_TAC "ut" (MATCH_MP (SET_RULE
       `u = t INTER w ==> !x:B. x IN u ==> x IN t`) th)))) THEN
  MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
   (ISPECL [`ring_of_integers (k:A ring)`; `s:(A->bool)->bool`]
     DEDEKIND_FINITE_PRIMES_COMMON_IDEAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. compact_in
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
         (adelic_principal_level k (ideal_pow (ring_of_integers k) j n) INTER
          finite_adelic_gl_subgroup k:gpsl_ad^2^2->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COMPACT_IN_ADELIC_PRINCIPAL_LEVEL_FINITE_GL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(gpsl_ad^2^2)topology`;
    `\n. adelic_principal_level (k:A ring)
           (ideal_pow (ring_of_integers k) j n) INTER
         finite_adelic_gl_subgroup k:gpsl_ad^2^2->bool`;
    `t:gpsl_ad^2^2->bool`] COMPACT_IN_NEST_SUBSET_OPEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY];
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(a:B->bool) SUBSET b ==> a INTER c SUBSET b INTER c`) THEN
      MATCH_MP_TAC ADELIC_PRINCIPAL_LEVEL_MONO THEN
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
      X_GEN_TAC `x:gpsl_ad^2^2` THEN DISCH_TAC THEN
      USE_THEN "ut" MATCH_MP_TAC THEN USE_THEN "six" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SMT_TAC[GPSL_PRINCIPAL_SUBSET_LEVEL_ZERO; SUBSET];
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC GPSL_PRINCIPAL_INTERS_TRIVIAL THEN
        EXISTS_TAC `\n. ideal_pow (ring_of_integers (k:A ring)) j n` THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[IDEAL_POW_MONO]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `~(ideal_pow (ring_of_integers (k:A ring)) j n = {ring_0 k})`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
     (ISPECL [`ring_of_integers (k:A ring)`; `j:A->bool`; `n:num`]
       IDEAL_POW_EQ_ZERO)) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k}) /\
        ideal_pow (ring_of_integers k) j n SUBSET p
        ==> p IN s`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `p:A->bool`; `j:A->bool`; `n:num`]
     IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `ideal_pow (ring_of_integers (k:A ring)) j n` THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GPS_LEVEL_PRINCIPAL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    UNDISCH_TAC
     `adelic_principal_level (k:A ring)
        (ideal_pow (ring_of_integers k) j n) INTER
      finite_adelic_gl_subgroup k SUBSET (t:gpsl_ad^2^2->bool)` THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_TAC THEN
    X_GEN_TAC `x:gpsl_ad^2^2` THEN STRIP_TAC THEN
    USE_THEN "tu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_PRINCIPAL and GPS_PRINCIPAL_LEVEL: corollaries of GPS_PRINCIPAL_SAME  *)
(* (the bad set of the principal level is s itself).                         *)
(* ------------------------------------------------------------------------- *)

let GPS_PRINCIPAL = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U
     ==> ?M. ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k}) /\
             adelic_principal_level k M INTER finite_adelic_gl_subgroup k
             SUBSET U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GPS_PRINCIPAL_SAME) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

remove_type_abbrev "gpsl_ad";;
remove_type_abbrev "gpsl_fa";;
remove_type_abbrev "gpsl_lf";;
the_interface := cbd_gps_levels_saved_interface;;
type_invention_error := cbd_gps_levels_saved_tie;;
