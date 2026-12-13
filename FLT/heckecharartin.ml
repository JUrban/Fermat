(* ========================================================================= *)
(* A character of the Galois group of an abelian extension of number fields  *)
(* as a Hecke character of finite order (Langlands-Tunnell).                 *)
(*                                                                           *)
(* Statement. Let l / k be an extension of number fields, Galois through h   *)
(* with abelian Galois group, and psi a group homomorphism from              *)
(* galois_group(k,l) h to C^x = unit_group complex_ring. Then there is a     *)
(* Hecke character chi of k of finite order (finite_order_hecke_character k  *)
(* chi: a homomorphism of the ideles unit_group(adele_ring k) to C^x, 1 on   *)
(* principal_ideles k, continuous for idele_topology k, with chi^n = 1 for   *)
(* some n > 0) such that at EVERY nonzero prime P of O_k chi is unramified   *)
(* iff psi is, and then chi takes at the uniformizer idele the value of psi  *)
(* at the Frobenius element:                                                 *)
(*                                                                           *)
(*   hecke_unramified_at k chi P <=> artin_unramified_at (k,l) h psi P,      *)
(*   artin_unramified_at (k,l) h psi P                                       *)
(*   ==> chi(uniformizer_idele k P) = artin_local_value (k,l) h psi P        *)
(*                                                                           *)
(* (artin_local_value is the value of psi at the Frobenius element of the    *)
(* prime of O_l over P that it chooses); psi is ramified at finitely many    *)
(* primes only (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_STRONG; any base *)
(* field k, with or without real places). The same chi has more properties:  *)
(* chi and psi have the same image, so chi is 1 on all ideles iff psi is 1   *)
(* on the Galois group; chi is 1 on the idelic norms from l; chi is 1 on the *)
(* ideles with finite part 1 that are positive at the real embeddings.       *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER is the form with a finite     *)
(* exceptional set s (the primes at which psi is ramified): outside s both   *)
(* are unramified and the values agree. The character is unique: Hecke       *)
(* characters that are unramified outside a finite set and agree at the      *)
(* uniformizer ideles of the primes outside it are equal on all ideles       *)
(* (HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES, from                              *)
(* HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1 of FLT/heckechar.ml and        *)
(* HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW of FLT/semilocal_ideles.ml;        *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_UNIQUE).                      *)
(*                                                                           *)
(* Route. chi = psi o art for the Artin map art of                           *)
(* IDELIC_ARTIN_RECIPROCITY_ABELIAN (FLT/cft_artin.ml): an epimorphism of    *)
(* the ideles of k onto the Galois group whose kernel is the principal       *)
(* ideles times the idelic norms from l and which is idele_frobenius_outside *)
(* (k,l) h S (the product of the Frobenius elements to the valuations,       *)
(* FLT/idele_frobenius.ml) on the ideles that are 1 modulo a modulus m0      *)
(* supported in S (idele_adjuster k m0 x 1), where S is a finite set of      *)
(* primes that contains the ramified ones. HCA_IDELIC_ARTIN_MAP restates     *)
(* that theorem with three additions. (1) art is continuous for the discrete *)
(* topology of the Galois group: its kernel contains the image of the idelic *)
(* norm, which is open (IDELIC_NORM_IMAGE_OPEN, FLT/cft_descent.ml), so the  *)
(* kernel is open (OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE) and    *)
(* CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE                                *)
(* (Multivariate/profinite_groups.ml) applies. (2) art is 1 on the unit      *)
(* ideles that are 1 modulo m0, where all valuations vanish                  *)
(* (IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES), in particular on the ideles with   *)
(* finite part 1 that are positive at the real embeddings                    *)
(* (IDELE_ADJUSTER_INFINITE_IDELE). (3) At a prime P outside S, art of the   *)
(* uniformizer idele is the Frobenius element: that idele is 1 modulo m0     *)
(* (IDELE_ADJUSTER_UNIFORMIZER_IDELE, from PRIME_IDELE_ADJUSTER_ONE of       *)
(* FLT/artin_symbol.ml) and has valuation 1 at P and 0 elsewhere             *)
(* (IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE, from                          *)
(* IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE of FLT/artin_symbol.ml).              *)
(*                                                                           *)
(* The local statement at an arbitrary prime P, ramified in l or not         *)
(* (HCA_ARTIN_MAP_CHARACTER_LOCAL), comes from the local compatibility of    *)
(* the Artin map: for a unit c of the completion K_P, art of the local idele *)
(* of c, divided by the v(c)-th power of the Frobenius element at Q over P,  *)
(* lies in the inertia group of Q (IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN,   *)
(* FLT/cft_local.ml), and the inertia group is the image of the local units  *)
(* of valuation 0 (DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN, *)
(* FLT/cft_local_odd.ml). The units of valuation 0 are higher_units_at       *)
(* (ring_of_integers k) P 0 (HCA_LOCAL_IDELE_HIGHER_UNITS) and the           *)
(* uniformizer idele is the local idele of a unit of valuation 1             *)
(* (HCA_UNIFORMIZER_IDELE_LOCAL). So psi o art is 1 on the local units at P  *)
(* iff psi is 1 on the inertia group, and if it is, psi o art takes the      *)
(* value of psi at the Frobenius element on the uniformizer idele.           *)
(* HCA_ARTIN_MAP_CHARACTERS adds, for the same art, S and m0, the properties *)
(* of psi o art for every character psi at once: a homomorphism as a         *)
(* composition; 1 on the principal ideles by the kernel; continuous as art   *)
(* is; of finite order since the Galois group is finite                      *)
(* (GROUP_POW_GROUP_ORDER); it admits the modulus m0 (hecke_admits_modulus); *)
(* the local statement at every prime; psi is unramified outside S since the *)
(* inertia groups are trivial there.                                         *)
(*                                                                           *)
(* The tower. For number fields k inside m inside l on one type (inclusions  *)
(* I), l / m abelian and psi a character of galois_group(m,l) I, the         *)
(* character chi of m comes with a finite set s of nonzero primes of O_k     *)
(* such that for every nonzero prime P of O_k outside s and every prime Q of *)
(* O_m over P, chi(uniformizer_idele m Q) = artin_local_value (m,l) I psi Q, *)
(* and chi and psi are unramified at Q                                       *)
(* (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_STRONG, with "over" as *)
(* P SUBSET Q, which is IMAGE h P SUBSET Q of ANT/relative_split.ml for h =  *)
(* I, and with all the properties of chi;                                    *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER with "over" as Q INTER  *)
(* ring_carrier(ring_of_integers k) = P, the form of lt_prime_over in        *)
(* FLT/ltgalois.ml; the two forms agree for these P and Q). For m / k of     *)
(* degree 2 this covers the two primes P1, P2 over a prime P that splits and *)
(* the prime Q over an inert one; no hypothesis on the degree is needed. The *)
(* set s consists of the primes of O_k under the primes of O_m at which psi  *)
(* is ramified (NUMBER_FIELD_PRIME_IDEAL_ABOVE, ANT/relative_split.ml).      *)
(*                                                                           *)
(* Conjugation. For f in galois_group(k,m) h the transport adele_transport   *)
(* (m,m) f of the ideles of m (FLT/adele_galois.ml) carries the uniformizer  *)
(* idele at P to an idele with infinite part 1 whose only component other    *)
(* than 1 is a unit of valuation 1 at the prime IMAGE f P                    *)
(* (ADELE_TRANSPORT_UNIFORMIZER_IDELE, from ADELE_TRANSPORT_LOCAL_IDELE of   *)
(* FLT/ideleclass_invariants.ml and                                          *)
(* FINITE_ADELE_VALUATION_GALOIS_TRANSPORT); so a character chi of the       *)
(* ideles that is unramified at IMAGE f P has chi(adele_transport (m,m) f    *)
(* (uniformizer_idele m P)) = chi(uniformizer_idele m (IMAGE f P))           *)
(* (HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE, by                          *)
(* HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE). The transported character x  *)
(* |-> chi(adele_transport (m,m) f x) of a Hecke character chi is a Hecke    *)
(* character (HECKE_CHARACTER_ADELE_TRANSPORT: the transport is a ring       *)
(* automorphism of the adeles that respects the diagonal,                    *)
(* ADELE_GALOIS_ACTION, and is continuous on the ideles,                     *)
(* IDELE_BASECHANGE_CLOSED_EMBEDDING of FLT/first_inequality.ml),            *)
(* unramified at P if chi is unramified at IMAGE f P                         *)
(* (HECKE_UNRAMIFIED_AT_ADELE_TRANSPORT). For the chi of the tower, f in     *)
(* galois_group(k,m) I and a prime Q of O_m with psi unramified at IMAGE f   *)
(* Q, this value is artin_local_value (m,l) I psi (IMAGE f Q) (a clause of   *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_STRONG;                 *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_CONJUGATE for the       *)
(* primes Q over a prime P outside s, where IMAGE f Q is again a prime over  *)
(* P by NUMBER_FIELD_GALOIS_IMAGE_PRIME_ABOVE): the conjugate character x    *)
(* |-> chi(adele_transport (m,m) f x) has at Q the value of psi at the       *)
(* Frobenius element of the conjugate prime. So chi is not fixed by the      *)
(* conjugation as soon as psi takes different values at the Frobenius        *)
(* elements of two conjugate primes over a prime outside s.                  *)
(*                                                                           *)
(* The conjugate character. Let s in galois_group(k,l) I be a lift of f in   *)
(* galois_group(k,m) I (s x = f x for x in m). Conjugation by s maps         *)
(* galois_group(m,l) I to itself and g |-> psi(s o g o inverse s) is again a *)
(* character (HCA_GALOIS_CHARACTER_CONJUGATE). For a prime Q' of O_l over Q  *)
(* with trivial inertia at IMAGE s Q', the Frobenius element of l / m at     *)
(* IMAGE s Q' is s o Frob(Q') o inverse s                                    *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_CONJUGATE_LIFT: both lie in the Galois    *)
(* group of l / m and act as x |-> x^N(Q) modulo IMAGE s Q', since N(IMAGE f *)
(* Q) = N(Q), NUMBER_FIELD_IDEAL_NORM_GALOIS_IMAGE; so they agree by         *)
(* DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ of FLT/idele_frobenius.ml).       *)
(* Hence outside a finite set the local values of the conjugate character at *)
(* Q are those of psi at IMAGE f Q (HCA_ARTIN_LOCAL_VALUE_CONJUGATE), and by *)
(* the uniqueness theorem the transported character x |->                    *)
(* chi(adele_transport (m,m) f x) of the character chi of psi is the         *)
(* character of the conjugate of psi, on all ideles                          *)
(* (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE, stated for any    *)
(* two Hecke characters with these local values). If psi is not fixed by the *)
(* conjugation with s, then chi is not fixed by the transport:               *)
(* chi(adele_transport (m,m) f x) differs from chi x for some idele x, since *)
(* the Artin map is onto                                                     *)
(* (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE_NE). For the chi   *)
(* of the tower both statements are clauses of                               *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_STRONG, and the second  *)
(* one is also a clause of                                                   *)
(* HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_CONJUGATE.              *)
(*                                                                           *)
(* General lemmas: GROUP_POW_UNIT_GROUP_COMPLEX_RING,                        *)
(* OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE,                        *)
(* HCA_UNIFORMIZER_IDELE_LOCAL, IDELE_ADJUSTER_INFINITE_IDELE,               *)
(* NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT,                                    *)
(* IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES, HCA_LOCAL_IDELE_HIGHER_UNITS,        *)
(* IDELE_ADJUSTER_UNIFORMIZER_IDELE,                                         *)
(* IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE,                                *)
(* NUMBER_FIELD_GALOIS_IMAGE_PRIME_ABOVE,                                    *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_CONJUGATE_LIFT,                            *)
(* HECKE_CHARACTER_ADELE_TRANSPORT, ADELE_TRANSPORT_UNIFORMIZER_IDELE,       *)
(* HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE,                              *)
(* HECKE_UNRAMIFIED_AT_ADELE_TRANSPORT and                                   *)
(* HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES. HCA_UNIFORMIZER_IDELE_VALUATION    *)
(* (the uniformizer idele is a unit idele with infinite part 1, valuation 1  *)
(* at P and 0 at the other primes) has the statement and the proof of        *)
(* UNIFORMIZER_IDELE_VALUATION of FLT/idelespart3.ml, a file outside the     *)
(* closure of this one (it loads the Haar measure files).                    *)
(*                                                                           *)
(* The file loads FLT/cft_descent.ml (the open norm subgroup),               *)
(* FLT/semilocal_ideles.ml (the local character at an unramified prime in    *)
(* terms of the uniformizer idele; its needs lines, FLT/heckechar.ml and     *)
(* FLT/adele_galois.ml, are needs lines of FLT/cft_descent.ml too) and       *)
(* FLT/artinabelian.ml (artin_local_value, artin_unramified_at; its closure  *)
(* contains FLT/cft_artin.ml, FLT/cft_local.ml, FLT/cft_local_odd.ml and     *)
(* FLT/ideleclass_invariants.ml), in this order: FLT/semilocal_ideles.ml     *)
(* is then read in the state that FLT/cft_descent.ml leaves (num priority,   *)
(* type_invention_error unset), before FLT/artinabelian.ml sets              *)
(* type_invention_error.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

needs "FLT/cft_descent.ml";;
needs "FLT/semilocal_ideles.ml";;
needs "FLT/artinabelian.ml";;

let heckecharartin_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Section 1. General lemmas. Powers in C^x.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_UNIT_GROUP_COMPLEX_RING = prove
 (`!(z:complex) n. group_pow (unit_group complex_ring) z n = z pow n`,
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The subgroup of the principal ideles times the idelic norms of a Galois   *)
(* extension is open in the ideles (it contains the image of the idelic      *)
(* norm, which is open).                                                     *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> open_in (idele_topology k)
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `principal_ideles k subgroup_of unit_group(adele_ring (k:A ring)) /\
    IMAGE (idelic_norm (k,l) (h:A->B))
          (group_carrier(unit_group(adele_ring l))) subgroup_of
    unit_group(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring(k:A ring))`;
    `IMAGE (idelic_norm (k,l) (h:A->B))
           (group_carrier(unit_group(adele_ring l)))`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; IDELIC_NORM_IMAGE_OPEN;
               IN_SUBGROUP_ID; GROUP_SETMUL_INC] THEN
  MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer idele at a nonzero prime P is a unit idele with infinite  *)
(* part 1, valuation 1 at P and 0 at the other nonzero primes. A copy of     *)
(* UNIFORMIZER_IDELE_VALUATION (FLT/idelespart3.ml, outside the closure of   *)
(* this file), statement and proof.                                          *)
(* ------------------------------------------------------------------------- *)

let HCA_UNIFORMIZER_IDELE_VALUATION = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k) /\
            !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(uniformizer_idele k P)) =
                    if Q = P then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[uniformizer_idele] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = &1`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_map k (w:A)`; `{P:A->bool}`]
      UNIT_IDELE_SPLIT_AT_PLACES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[adele_map; IN_SING; SND] THEN
      MATCH_MP_TAC EQ_IMP THEN REPEAT AP_TERM_TAC THEN ABS_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) P
          (finite_adele_map (ring_of_integers k,k) I (w:A))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP]];
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) Q
          (ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]]]]);;

(* ------------------------------------------------------------------------- *)
(* Local ideles (component c at P, 1 elsewhere, infinite part 1): c lies in  *)
(* higher_units_at (ring_of_integers k) P 0 iff c is a unit of the           *)
(* completion and the local idele has valuation 0 at P; the uniformizer      *)
(* idele is the local idele of a unit of valuation 1.                        *)
(* ------------------------------------------------------------------------- *)

let HCA_LOCAL_IDELE_HIGHER_UNITS = prove
 (`!(k:A ring) P (t:(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (t IN higher_units_at (ring_of_integers k) P 0 <=>
             ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t /\
             finite_adele_valuation (ring_of_integers k) P
              (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                ~(Q = {ring_0 k})}
                (\Q. if Q = P then t
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q)))) =
             &0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:(num->A->bool)#(num->A->bool)->bool)`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y = RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                         ~(Q = {ring_0 k})}
         (\Q. if Q = P then (t:(num->A->bool)#(num->A->bool)->bool)
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q)))` THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
    y P = (t:(num->A->bool)#(num->A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                     `t:(num->A->bool)#(num->A->bool)->bool`]
        LOCAL_IDELES_UNIT) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring;
                      RING_UNIT_PROD_RING] THEN
      SIMP_TAC[];
      EXPAND_TAC "y" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
                 `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let HCA_UNIFORMIZER_IDELE_LOCAL = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?c. ring_unit (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) c /\
                finite_adele_valuation (ring_of_integers k) P
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then c
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q)))) =
                &1 /\
                uniformizer_idele k P =
                (ring_1(infinite_adele_ring k),
                 RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                  ~(Q = {ring_0 k})}
                  (\Q. if Q = P then c
                       else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `finite_adele_map (ring_of_integers k,k) I
     (@w:A. w IN ring_carrier(ring_of_integers k) /\
            ~(w = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P w = &1) P` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (MP_TAC o SPEC `P:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[uniformizer_idele; SND] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
              IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1 o CONJUNCT2)
  THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Moduli: the uniformizer idele at P is 1 modulo every m that P does not    *)
(* contain, and an idele with finite part 1 that is positive at the real     *)
(* embeddings is a unit idele that is 1 modulo every m (idele_adjuster k m x *)
(* 1). The prime of O_l over P chosen by the Frobenius maps. The Frobenius   *)
(* map outside S is 1 on the unit ideles and is the Frobenius element at P   *)
(* on the uniformizer idele of a prime P outside S.                          *)
(* ------------------------------------------------------------------------- *)

let IDELE_ADJUSTER_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (m:A->bool) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(m SUBSET P)
        ==> idele_adjuster k m (uniformizer_idele k P) (ring_1 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_IDELE_ADJUSTER_ONE THEN
  EXISTS_TAC `P:A->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[uniformizer_idele; SND] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

let IDELE_ADJUSTER_INFINITE_IDELE = prove
 (`!(k:A ring) (m:A->bool)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) x /\
        SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
        ==> x IN unit_ideles_outside k {} /\
            idele_adjuster k m x (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P
             (ring_1(finite_adele_ring(ring_of_integers(k:A ring)))) = &0 /\
            ring_1(finite_adele_ring(ring_of_integers k)) P =
            ring_1(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                      RING_OF_INTEGERS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM;
                 FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY; RING_UNIT_1;
                 RING_OF_INTEGERS];
    REWRITE_TAC[idele_adjuster] THEN
    ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; RING_1] THEN
    ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL]]);;

let NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> prime_ideal (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q) /\
            IMAGE h P SUBSET
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY;
               IN_ELIM_THM] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE o CONJUNCT2));;

let IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) S u.
        number_field k /\ u IN unit_ideles_outside k {}
        ==> idele_frobenius_outside (k,l) h S u =
            group_id(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_frobenius_outside] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers k) Q
      (SND(u:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC `u IN unit_ideles_outside (k:A ring) {}` THEN
    ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM;
                 FINITE_UNIT_IDELES_OUTSIDE; DEDEKIND_RING_OF_INTEGERS;
                 NOT_IN_EMPTY] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GROUP_ZPOW_0]]);;

let IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) S P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S)
        ==> idele_frobenius_outside (k,l) h S (uniformizer_idele k P) =
            frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The Artin map of an abelian extension:                         *)
(* IDELIC_ARTIN_RECIPROCITY_ABELIAN with its continuity for the discrete     *)
(* topology, its values on the unit ideles that are 1 modulo m0 and on the   *)
(* ideles with finite part 1, and its values at the uniformizer ideles of    *)
(* the primes outside S.                                                     *)
(* ------------------------------------------------------------------------- *)

let HCA_IDELIC_ARTIN_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art S m0.
              group_epimorphism
                (unit_group(adele_ring k),galois_group(k,l) h) art /\
              group_kernel
                (unit_group(adele_ring k),galois_group(k,l) h) art =
              group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))) /\
              continuous_map
                (idele_topology k,
                 discrete_topology(group_carrier(galois_group(k,l) h)))
                art /\
              FINITE S /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN S) /\
                     prime_ideal (ring_of_integers l) Q /\
                     IMAGE h P SUBSET Q
                     ==> group_carrier(inertia_group(k,l) h
                           (ring_of_integers l) Q) = {I}) /\
              ring_ideal (ring_of_integers k) m0 /\
              ~(m0 = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ m0 SUBSET P
                   ==> P IN S) /\
              (!x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x) /\
              (!u. u IN unit_ideles_outside k {} /\
                   idele_adjuster k m0 u (ring_1 k)
                   ==> art u = group_id(galois_group(k,l) h)) /\
              (!x. ring_unit (adele_ring k) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
                   (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
                   ==> art x = group_id(galois_group(k,l) h)) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN S)
                   ==> art(uniformizer_idele k P) =
                       frobenius_element (k,l) h (ring_of_integers l)
                        (@Q. prime_ideal (ring_of_integers l) Q /\
                             IMAGE h P SUBSET Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_ARTIN_RECIPROCITY_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `S:(A->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m0:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[group_kernel] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `!u. u IN unit_ideles_outside k {} /\
        idele_adjuster (k:A ring) m0 u (ring_1 k)
        ==> (art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) u =
            group_id(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`;
      `galois_group(k:A ring,l:B ring) (h:A->B)`;
      `idele_topology(k:A ring)`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
      CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[group_kernel] THEN
    MATCH_MP_TAC OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_ADJUSTER_INFINITE_IDELE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `idele_adjuster (k:A ring) m0 (uniformizer_idele k P) (ring_1 k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDELE_ADJUSTER_UNIFORMIZER_IDELE THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Characters. The local statement at an arbitrary nonzero prime  *)
(* P for a map art with the properties of IDELIC_ARTIN_RECIPROCITY_ABELIAN:  *)
(* psi o art is unramified at P iff psi is, and then its value at the        *)
(* uniformizer idele is the value of psi at the Frobenius element.           *)
(* ------------------------------------------------------------------------- *)

let HCA_ARTIN_MAP_CHARACTER_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
    (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_epimorphism
          (unit_group(adele_ring k),galois_group(k,l) h) art /\
        group_kernel
          (unit_group(adele_ring k),galois_group(k,l) h) art =
        group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k,l) h)
                 (group_carrier(unit_group(adele_ring l)))) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> (hecke_unramified_at k (psi o art) P <=>
             artin_unramified_at (k,l) h psi P) /\
            (artin_unramified_at (k,l) h psi P
             ==> psi(art(uniformizer_idele k P)) =
                 artin_local_value (k,l) h psi P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `!x. x IN principal_ideles k
        ==> (art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x =
            group_id(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `x IN group_kernel (unit_group(adele_ring(k:A ring)),
                         galois_group(k,l:B ring) (h:A->B))
       (art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`;
        `IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
               (group_carrier(unit_group(adele_ring l)))`]
       (CONJUNCT2 GROUP_SETMUL_INC)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
        MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[group_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring k))
        ==> ((art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x =
             group_id(galois_group(k,l:B ring) (h:A->B)) <=>
             x IN group_setmul (unit_group(adele_ring k))
                   (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                     (group_carrier(unit_group(adele_ring l)))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_kernel")) (concl th))) THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:(B->B)->complex)(group_id(galois_group(k:A ring,l:B ring) h)) =
    Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`psi:(B->B)->complex`; `galois_group(k:A ring,l:B ring) (h:A->B)`;
      `unit_group complex_ring`] GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[artin_unramified_at; artin_local_value] THEN
  ABBREV_TAC
   `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\
             IMAGE (h:A->B) P SUBSET Q` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  ABBREV_TAC
   `ph = frobenius_element (k:A ring,l:B ring) (h:A->B)
           (ring_of_integers l) Q0` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. ring_unit (fraction_ring(adic_completion_ring
                                  (ring_of_integers(k:A ring)) P)) c
        ==> (art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P then c
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))
            IN group_carrier(galois_group(k,l:B ring) (h:A->B)) /\
            group_div (galois_group(k,l) h)
             (art (ring_1(infinite_adele_ring k),
                   RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                    ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) Q)))))
             (group_zpow (galois_group(k,l) h) ph
               (finite_adele_valuation (ring_of_integers k) P
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then c
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q))))))
            IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q0)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(unit_group(adele_ring(k:A ring)),
                           galois_group(k,l:B ring) (h:A->B))
         (art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC LOCAL_IDELES_UNIT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!s. s IN group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
                            (ring_of_integers l) Q0)
        ==> (psi:(B->B)->complex) s = Cx(&1)` THEN
  ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
      X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_SIMP_TAC[HCA_LOCAL_IDELE_HIGHER_UNITS] THEN STRIP_TAC THEN
      USE_THEN "loc" (MP_TAC o SPEC
       `t:(num->A->bool)#(num->A->bool)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_0; group_div; GROUP_INV_ID] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HCA_UNIFORMIZER_IDELE_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)#(num->A->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC
       `c:(num->A->bool)#(num->A->bool)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MP_TAC(ISPECL
       [`galois_group(k:A ring,l:B ring) (h:A->B)`;
        `unit_group complex_ring`; `psi:(B->B)->complex`]
       GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[group_div; UNIT_GROUP_COMPLEX_RING] THEN
      SUBGOAL_THEN `~((psi:(B->B)->complex) ph = Cx(&0))` MP_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                             unit_group complex_ring) psi` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        MATCH_ACCEPT_TAC(COMPLEX_FIELD
         `!a b. ~(b = Cx(&0)) ==> a * inv b = Cx(&1) ==> a = b`)]];
    REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
      `P:A->bool`; `Q0:B->bool`;
      `\c:(num->A->bool)#(num->A->bool)->bool.
          (ring_1(infinite_adele_ring(k:A ring)),
           RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                             ~(P' = {ring_0 k})}
            (\P'. if P' = P then c
                  else ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))))`]
     DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[SND] THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `s:B->B`) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)#(num->A->bool)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HCA_LOCAL_IDELE_HIGHER_UNITS]]);;

(* ------------------------------------------------------------------------- *)
(* For one Artin map art, with S and m0: psi o art is a Hecke character of   *)
(* finite order for every character psi of the Galois group, with the local  *)
(* statement at every prime.                                                 *)
(* ------------------------------------------------------------------------- *)

let HCA_ARTIN_MAP_CHARACTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art S m0.
              group_epimorphism
                (unit_group(adele_ring k),galois_group(k,l) h) art /\
              group_kernel
                (unit_group(adele_ring k),galois_group(k,l) h) art =
              group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))) /\
              continuous_map
                (idele_topology k,
                 discrete_topology(group_carrier(galois_group(k,l) h)))
                art /\
              FINITE S /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN S) /\
                     prime_ideal (ring_of_integers l) Q /\
                     IMAGE h P SUBSET Q
                     ==> group_carrier(inertia_group(k,l) h
                           (ring_of_integers l) Q) = {I}) /\
              ring_ideal (ring_of_integers k) m0 /\
              ~(m0 = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ m0 SUBSET P
                   ==> P IN S) /\
              (!x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x) /\
              (!u. u IN unit_ideles_outside k {} /\
                   idele_adjuster k m0 u (ring_1 k)
                   ==> art u = group_id(galois_group(k,l) h)) /\
              (!x. ring_unit (adele_ring k) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
                   (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
                   ==> art x = group_id(galois_group(k,l) h)) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN S)
                   ==> art(uniformizer_idele k P) =
                       frobenius_element (k,l) h (ring_of_integers l)
                        (@Q. prime_ideal (ring_of_integers l) Q /\
                             IMAGE h P SUBSET Q)) /\
              !psi. group_homomorphism
                     (galois_group(k,l) h,unit_group complex_ring) psi
                    ==> finite_order_hecke_character k (psi o art) /\
                        hecke_admits_modulus k (psi o art) m0 /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})
                             ==> (hecke_unramified_at k (psi o art) P <=>
                                  artin_unramified_at (k,l) h psi P) /\
                                 (artin_unramified_at (k,l) h psi P
                                  ==> psi(art(uniformizer_idele k P)) =
                                      artin_local_value (k,l) h psi P)) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ ~(P IN S)
                             ==> artin_unramified_at (k,l) h psi P) /\
                        (!x. ring_unit (adele_ring k) x /\
                             SND x =
                             ring_1(finite_adele_ring(ring_of_integers k)) /\
                             (!g. g IN real_embeddings k
                                  ==> &0 < Re(FST x g))
                             ==> psi(art x) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] HCA_IDELIC_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `S:(A->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m0:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?S m0.
       FINITE S /\
       (!P. P IN S
            ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
       (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN S) /\
              prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
              ==> group_carrier(inertia_group(k:A ring,l:B ring) h
                                 (ring_of_integers l) Q) = {I}) /\
       ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
       (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            m0 SUBSET P
            ==> P IN S) /\
       !x. idele_adjuster k m0 x (ring_1 k)
           ==> (art:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
               x = idele_frobenius_outside (k,l) h S x`
  ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`S:(A->bool)->bool`; `m0:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "idele_frobenius_outside")) (concl th))) THEN
  X_GEN_TAC `psi:(B->B)->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `(psi:(B->B)->complex)(group_id(galois_group(k:A ring,l:B ring) h)) =
    Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`psi:(B->B)->complex`; `galois_group(k:A ring,l:B ring) (h:A->B)`;
      `unit_group complex_ring`] GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring(k:A ring)))
        ==> (art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x
            IN group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(unit_group(adele_ring(k:A ring)),
                         galois_group(k,l:B ring) (h:A->B))
       (art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_admits_modulus (k:A ring)
     ((psi:(B->B)->complex) o
      (art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)) m0`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_admits_modulus; o_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_order_hecke_character; hecke_character; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `x IN group_kernel (unit_group(adele_ring(k:A ring)),
                         galois_group(k,l:B ring) (h:A->B))
       (art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`;
        `IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
               (group_carrier(unit_group(adele_ring l)))`]
       (CONJUNCT2 GROUP_SETMUL_INC)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
        MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `discrete_topology
       (group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                    TOPSPACE_EUCLIDEAN; SUBSET_UNIV];
    EXISTS_TAC
     `CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))` THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:B ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    REWRITE_TAC[GSYM GROUP_POW_UNIT_GROUP_COMPLEX_RING] THEN
    MP_TAC(ISPECL
     [`galois_group(k:A ring,l:B ring) (h:A->B)`;
      `unit_group complex_ring`; `psi:(B->B)->complex`]
     GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_POW_GROUP_ORDER]);
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
      `psi:(B->B)->complex`; `P:A->bool`]
     HCA_ARTIN_MAP_CHARACTER_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[artin_unramified_at] THEN
    SUBGOAL_THEN
     `group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
        (ring_of_integers l)
        (@Q. prime_ideal (ring_of_integers l) Q /\
             IMAGE h (P:A->bool) SUBSET Q)) = {I}`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
      UNDISCH_TAC
       `(psi:(B->B)->complex)
        (group_id(galois_group(k:A ring,l:B ring) h)) = Cx(&1)` THEN
      REWRITE_TAC[GALOIS_GROUP]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The character chi of a given psi with all its properties (unramified      *)
(* exactly where psi is, with the values of psi at the Frobenius elements;   *)
(* same image as psi, so trivial iff psi is; 1 on the idelic norms from l; 1 *)
(* on the ideles with finite part 1 that are positive at the real            *)
(* embeddings), and the main theorem in the form with a finite exceptional   *)
(* set.                                                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_STRONG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> ?chi.
              finite_order_hecke_character k chi /\
              FINITE {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}) /\
                          ~artin_unramified_at (k,l) h psi P} /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k})
                   ==> (hecke_unramified_at k chi P <=>
                        artin_unramified_at (k,l) h psi P) /\
                       (artin_unramified_at (k,l) h psi P
                        ==> chi(uniformizer_idele k P) =
                            artin_local_value (k,l) h psi P)) /\
              IMAGE chi (group_carrier(unit_group(adele_ring k))) =
              IMAGE psi (group_carrier(galois_group(k,l) h)) /\
              ((!x. x IN group_carrier(unit_group(adele_ring k))
                    ==> chi x = Cx(&1)) <=>
               (!g. g IN group_carrier(galois_group(k,l) h)
                    ==> psi g = Cx(&1))) /\
              (!y. y IN group_carrier(unit_group(adele_ring l))
                   ==> chi(idelic_norm (k,l) h y) = Cx(&1)) /\
              (!x. ring_unit (adele_ring k) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
                   (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
                   ==> chi x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    HCA_ARTIN_MAP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
   (X_CHOOSE_THEN `s:(A->bool)->bool`
     (X_CHOOSE_THEN `m0:A->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `psi:(B->B)->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(psi:(B->B)->complex) o
    (art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
  ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_epimorphism]) THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN
  CONJ_TAC THENL
   [UNDISCH_THEN
     `IMAGE (art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
            (group_carrier(unit_group(adele_ring(k:A ring)))) =
      group_carrier(galois_group(k,l:B ring) (h:A->B))`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `y:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,l:B ring) (h:A->B) y IN
    group_kernel (unit_group(adele_ring k),galois_group(k,l) h)
      (art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`;
      `IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
             (group_carrier(unit_group(adele_ring l)))`]
     (CONJUNCT1 GROUP_SETMUL_INC)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`psi:(B->B)->complex`; `galois_group(k:A ring,l:B ring) (h:A->B)`;
      `unit_group complex_ring`] GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Uniqueness: two Hecke characters that are unramified outside a *)
(* finite set and agree at the uniformizer ideles of the primes outside it   *)
(* are equal; so the character of psi is unique.                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES = prove
 (`!(k:A ring)
    (chi1:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (chi2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) S.
        number_field k /\ hecke_character k chi1 /\ hecke_character k chi2 /\
        FINITE S /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> hecke_unramified_at k chi1 P /\
                 hecke_unramified_at k chi2 P /\
                 chi1(uniformizer_idele k P) = chi2(uniformizer_idele k P))
        ==> !x. x IN group_carrier(unit_group(adele_ring k))
                ==> chi1 x = chi2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
      (chi1:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) /\
    group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
      (chi2:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[hecke_character]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring k))
        ==> ~((chi2:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              x = Cx(&0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_character k
       (chi2:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    SIMP_TAC[HECKE_CHARACTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x. (chi1:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x *
         inv((chi2:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
             x)`;
    `S:(A->bool)->bool`] HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `chi1:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `\x. inv((chi2:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                 x)`] HECKE_CHARACTER_MUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKE_CHARACTER_INV];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`P:A->bool`; `t:(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `hecke_local_character k
       (\x. (chi1:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            x *
            inv((chi2:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                x)) P t =
      hecke_local_character k chi1 P t *
      inv(hecke_local_character k chi2 P t)`
    SUBST1_TAC THENL [REWRITE_TAC[hecke_local_character]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `chi1:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `P:A->bool`; `t:(num->A->bool)#(num->A->bool)->bool`]
     HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `chi2:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `P:A->bool`; `t:(num->A->bool)#(num->A->bool)->bool`]
     HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC(SYM th)) THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COMPLEX_MUL_RINV THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun u -> is_const u &&
             fst(dest_const u) = "group_zpow")) (concl th))) THEN
    REWRITE_TAC[hecke_local_character] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LOCAL_IDELES_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  ASM_CASES_TAC `ring_unit (adele_ring k)
       (x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  CONV_TAC COMPLEX_FIELD);;

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_UNIQUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (chi':((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    s s'.
        number_field k /\
        hecke_character k chi /\ FINITE s /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> hecke_unramified_at k chi P /\
                 chi(uniformizer_idele k P) =
                 artin_local_value (k,l) h psi P) /\
        hecke_character k chi' /\ FINITE s' /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s')
             ==> hecke_unramified_at k chi' P /\
                 chi'(uniformizer_idele k P) =
                 artin_local_value (k,l) h psi P)
        ==> !x. x IN group_carrier(unit_group(adele_ring k))
                ==> chi x = chi' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES THEN
  EXISTS_TAC `(s:(A->bool)->bool) UNION s'` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. Conjugation: the transport of the uniformizer idele at P under *)
(* an automorphism f is an idele with infinite part 1 whose only component   *)
(* other than 1 is a unit of valuation 1 at IMAGE f P; so a character of the *)
(* ideles that is unramified at IMAGE f P takes there the value at the       *)
(* uniformizer idele of IMAGE f P. The transport of a Hecke character is a   *)
(* Hecke character, unramified at P if the character is unramified at IMAGE  *)
(* f P. The conjugates of a prime over P are primes over P. The Frobenius    *)
(* element of l / m at the image of a prime Q' of O_l under a lift s to l of *)
(* an automorphism f of m is the conjugate by s of the Frobenius element at  *)
(* Q'.                                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELE_TRANSPORT_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B) P.
        number_field m /\ f IN group_carrier(galois_group(k,m) h) /\
        prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m})
        ==> ?t. ring_unit (fraction_ring(adic_completion_ring
                             (ring_of_integers m) (IMAGE f P))) t /\
                dedekind_valuation
                 (adic_completion_ring (ring_of_integers m) (IMAGE f P),
                  fraction_ring(adic_completion_ring (ring_of_integers m)
                                 (IMAGE f P)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers m) (IMAGE f P))
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers m)
                                               (IMAGE f P)) a})
                 (ideal_generated
                   (adic_completion_ring (ring_of_integers m) (IMAGE f P))
                   (IMAGE (adic_completion_ring_map (ring_of_integers m)
                                                    (IMAGE f P))
                          (IMAGE f P)))
                 t = &1 /\
                adele_transport (m,m) f (uniformizer_idele m P) =
                (ring_1(infinite_adele_ring m),
                 RESTRICTION {Q | prime_ideal (ring_of_integers m) Q /\
                                  ~(Q = {ring_0 m})}
                  (\Q. if Q = IMAGE f P then t
                       else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers m) Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers m,ring_of_integers m) (f:B->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(m:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers m) = ring_0(m:B ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B ring`; `P:B->bool`] HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (MP_TAC o SPEC `P:B->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `c = finite_adele_map (ring_of_integers m,m) I
         (@w. w IN ring_carrier(ring_of_integers m) /\
              ~(w = ring_0 m) /\
              dedekind_valuation (ring_of_integers m,m) I (P:B->bool) w =
              &1) P` THEN
  ABBREV_TAC `x = SND(uniformizer_idele (m:B ring) P)` THEN
  SUBGOAL_THEN
   `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P = c`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "c"] THEN
    REWRITE_TAC[uniformizer_idele; SND] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers(m:B ring)))
     (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    UNDISCH_TAC `ring_unit (adele_ring m) (uniformizer_idele (m:B ring) P)`
    THEN
    SPEC_TAC(`uniformizer_idele (m:B ring) P`,
             `u:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers m) P))
     (c:(num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (finite_adele_ring(ring_of_integers(m:B ring)))
       (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`; `f:B->B`;
    `P:B->bool`; `IMAGE (f:B->B) P`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  EXISTS_TAC
   `adic_completion_field_hom (ring_of_integers m,ring_of_integers m)
     (f:B->B) P (IMAGE f P) (c:(num->B->bool)#(num->B->bool)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers(m:B ring)) P)`
    THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`;
      `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
     FINITE_ADELE_VALUATION_GALOIS_TRANSPORT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    REWRITE_TAC[finite_adele_valuation] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`;
      `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `P:B->bool`; `IMAGE (f:B->B) P`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`;
      `c:(num->B->bool)#(num->B->bool)->bool`]
     ADELE_TRANSPORT_LOCAL_IDELE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[uniformizer_idele] THEN
    ASM_REWRITE_TAC[]]);;

let HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) P.
        number_field m /\ f IN group_carrier(galois_group(k,m) h) /\
        prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
        group_homomorphism (unit_group(adele_ring m),unit_group complex_ring)
                           chi /\
        hecke_unramified_at m chi (IMAGE f P)
        ==> chi(adele_transport (m,m) f (uniformizer_idele m P)) =
            chi(uniformizer_idele m (IMAGE f P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`]
    ADELE_TRANSPORT_UNIFORMIZER_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->B->bool)#(num->B->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS]]);;

let HECKE_CHARACTER_ADELE_TRANSPORT = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
        number_field m /\ f IN group_carrier(galois_group(k,m) h) /\
        hecke_character m chi
        ==> hecke_character m (chi o adele_transport (m,m) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "map"))) THEN
  SUBGOAL_THEN `ring_homomorphism(m,m) (f:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring m),unit_group(adele_ring m))
     (adele_transport (m:B ring,m) (f:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  REWRITE_TAC[hecke_character] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(m:B ring))` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[principal_ideles; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier m` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `(f:B->B) y` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `m:B ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology(m:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    MP_TAC(ISPECL [`m:B ring`; `m:B ring`; `f:B->B`]
      IDELE_BASECHANGE_CLOSED_EMBEDDING) THEN
    ASM_SIMP_TAC[]]);;

let HECKE_UNRAMIFIED_AT_ADELE_TRANSPORT = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) P.
        number_field m /\ f IN group_carrier(galois_group(k,m) h) /\
        prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
        hecke_unramified_at m chi (IMAGE f P)
        ==> hecke_unramified_at m (chi o adele_transport (m,m) f) P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
  STRIP_TAC THEN
  X_GEN_TAC `t:(num->B->bool)#(num->B->bool)->bool` THEN
  ASM_SIMP_TAC[HCA_LOCAL_IDELE_HIGHER_UNITS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`;
    `t:(num->B->bool)#(num->B->bool)->bool`]
   ADELE_TRANSPORT_LOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    SUBST1_TAC th THEN
    MP_TAC(REWRITE_RULE[adele_transport; PAIR_EQ; FST; SND] th)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HCA_LOCAL_IDELE_HIGHER_UNITS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers(m:B ring)) P)`
    THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL
     [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`; `f:B->B`;
      `P:B->bool`; `IMAGE (f:B->B) P`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ring_automorphism;
                    GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      SIMP_TAC[]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun u -> is_const u &&
             fst(dest_const u) = "finite_adele_transport")) (concl th))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`;
      `RESTRICTION {Q | prime_ideal (ring_of_integers(m:B ring)) Q /\
                        ~(Q = {ring_0 m})}
        (\Q. if Q = P then (t:(num->B->bool)#(num->B->bool)->bool)
             else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers m) Q)))`]
     FINITE_ADELE_VALUATION_GALOIS_TRANSPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MP_TAC(ISPECL [`m:B ring`; `P:B->bool`;
                   `t:(num->B->bool)#(num->B->bool)->bool`]
      LOCAL_IDELES_UNIT) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING] THEN
    SIMP_TAC[]]);;

let NUMBER_FIELD_GALOIS_IMAGE_PRIME_ABOVE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) (f:B->B) P Q.
        number_field m /\ f IN group_carrier(galois_group(k,m) h) /\
        P SUBSET ring_carrier k /\
        prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
        IMAGE h P SUBSET Q
        ==> prime_ideal (ring_of_integers m) (IMAGE f Q) /\
            ~(IMAGE f Q = {ring_0 m}) /\
            IMAGE h P SUBSET IMAGE f Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) a` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:B ring`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ASM SET_TAC[]]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_CONJUGATE_LIFT = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (f:B->B) (s:B->B) Q Q'.
        number_field m /\ number_field l /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\
        f IN group_carrier(galois_group(k,m) I) /\
        s IN group_carrier(galois_group(k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
        prime_ideal (ring_of_integers l) Q' /\ Q SUBSET Q' /\
        group_carrier(inertia_group(m,l) I (ring_of_integers l)
                        (IMAGE s Q')) = {I}
        ==> frobenius_element (m,l) I (ring_of_integers l) (IMAGE s Q') =
            s o frobenius_element (m,l) I (ring_of_integers l) Q' o
            inverse s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:B->B) permutes ring_carrier l /\ ring_homomorphism(l,l) s /\
    ring_automorphism l s /\
    inverse s permutes ring_carrier l /\
    ring_homomorphism(l,l) (inverse s) /\
    ring_automorphism l (inverse s) /\
    IMAGE (inverse s) (ring_carrier(ring_of_integers l)) SUBSET
    ring_carrier(ring_of_integers l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; GALOIS_GROUP_RING_HOMOMORPHISM;
                  GALOIS_GROUP_INVERSE; GALOIS_GROUP_RING_OF_INTEGERS;
                  GALOIS_GROUP_RING_AUTOMORPHISM; PERMUTES_INVERSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B->B`; `ring_carrier(l:B ring)`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(m:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `s:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q':B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `(Q:B->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET;
                  SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:B->B) Q SUBSET IMAGE (s:B->B) Q'` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `q:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `q:B` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC
   `fr = frobenius_element (m:B ring,l:B ring) I (ring_of_integers l) Q'` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `IMAGE (f:B->B) Q`;
                 `IMAGE (s:B->B) Q'`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `m:B ring`; `f:B->B`; `Q:B->bool`]
    NUMBER_FIELD_IDEAL_NORM_GALOIS_IMAGE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC
   `fr1 = frobenius_element (m:B ring,l:B ring) I (ring_of_integers l)
            (IMAGE (s:B->B) Q')` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:B->B) IN group_carrier(galois_group(m:B ring,l:B ring) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(fr:B->B) IN group_carrier(decomposition_group(m:B ring,l:B ring) I Q')`
    THEN SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((s:B->B) o (fr:B->B) o inverse s) IN
    group_carrier(galois_group(m:B ring,l:B ring) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(fr:B->B) IN group_carrier(galois_group(m:B ring,l:B ring) I)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`I:B->B`; `f:B->B`; `k:B ring`; `m:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
      SUBGOAL_THEN `inverse (f:B->B) x IN ring_carrier m` ASSUME_TAC THENL
       [ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN `inverse (s:B->B) x = inverse (f:B->B) x` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`I:B->B`; `m:B ring`; `l:B ring`; `IMAGE (s:B->B) Q'`]
   DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ABBREV_TAC `y = inverse (s:B->B) x` THEN
  SUBGOAL_THEN
   `(y:B) IN ring_carrier(ring_of_integers l) /\ (s:B->B) y = x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
    (fr:B->B) y IN ring_carrier l /\ (fr1:B->B) x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
    MP_TAC(ISPECL [`I:B->B`; `fr:B->B`; `m:B ring`; `l:B ring`]
      GALOIS_GROUP_PERMUTES) THEN
    MP_TAC(ISPECL [`I:B->B`; `fr1:B->B`; `m:B ring`; `l:B ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(fr1:B->B) IN group_carrier(galois_group(m:B ring,l:B ring) I)`
    (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC
       `(fr1:B->B) IN
        group_carrier(decomposition_group(m:B ring,l:B ring) I
                        (IMAGE (s:B->B) Q'))` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ASM_SMT_TAC[PERMUTES_IN_IMAGE; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((fr1:B->B) x) ((s:B->B) ((fr:B->B) y)) =
    ring_sub (ring_of_integers l)
     (ring_sub l (fr1 x)
       (ring_pow l x (ideal_norm (ring_of_integers(m:B ring)) Q)))
     (s (ring_sub l (fr y)
          (ring_pow l y (ideal_norm (ring_of_integers(m:B ring)) Q))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (u:B) v =
      ring_sub r (ring_sub r u w) (ring_sub r v w)`) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 6. The conjugate character. For a lift s to l of an automorphism  *)
(* f of m, g |-> psi(s o g o inverse s) is a character of the Galois group   *)
(* of l / m; outside a finite set its local values at Q are those of psi at  *)
(* IMAGE f Q; so the transport by f of the character of psi is the character *)
(* of the conjugate of psi, and it differs from the character of psi if the  *)
(* conjugate of psi differs from psi.                                        *)
(* ------------------------------------------------------------------------- *)

let HCA_GALOIS_CHARACTER_CONJUGATE = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (f:B->B) (s:B->B)
    (psi:(B->B)->complex).
        f IN group_carrier(galois_group(k,m) I) /\
        s IN group_carrier(galois_group(k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi
        ==> (!g. g IN group_carrier(galois_group(m,l) I)
                 ==> s o g o inverse s IN
                     group_carrier(galois_group(m,l) I)) /\
            group_homomorphism(galois_group(m,l) I,unit_group complex_ring)
              (\g. psi(s o g o inverse s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:B->B) permutes ring_carrier l /\ ring_automorphism l s /\
    inverse s permutes ring_carrier l /\
    ring_automorphism l (inverse s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; GALOIS_GROUP_INVERSE;
                  GALOIS_GROUP_RING_AUTOMORPHISM; PERMUTES_INVERSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B->B`; `ring_carrier(l:B ring)`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`I:B->B`; `f:B->B`; `k:B ring`; `m:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
      SUBGOAL_THEN `inverse (f:B->B) x IN ring_carrier m` ASSUME_TAC THENL
       [ASM_MESON_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN `inverse (s:B->B) x = inverse (f:B->B) x` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o check
   (fun th -> can (find_term (fun t -> is_var t &&
                     fst(dest_var t) = "psi")) (concl th))) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; GALOIS_GROUP] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GALOIS_GROUP)] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:B->B`; `g2:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:B->B) o (g1 o g2) o inverse s =
    (s o g1 o inverse s) o (s o g2 o inverse s)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let HCA_ARTIN_LOCAL_VALUE_CONJUGATE = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (f:B->B) (s:B->B)
    (psi:(B->B)->complex) S Q.
        number_field m /\ number_field l /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\ abelian_group(galois_group(m,l) I) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi /\
        f IN group_carrier(galois_group(k,m) I) /\
        s IN group_carrier(galois_group(k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        (!P Q'. prime_ideal (ring_of_integers m) P /\ ~(P = {ring_0 m}) /\
                ~(P IN S) /\
                prime_ideal (ring_of_integers l) Q' /\ IMAGE I P SUBSET Q'
                ==> group_carrier(inertia_group(m,l) I
                                   (ring_of_integers l) Q') = {I}) /\
        prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
        ~(Q IN S) /\ ~(IMAGE f Q IN S)
        ==> artin_unramified_at (m,l) I psi (IMAGE f Q) /\
            artin_unramified_at (m,l) I (\g. psi(s o g o inverse s)) Q /\
            artin_local_value (m,l) I (\g. psi(s o g o inverse s)) Q =
            artin_local_value (m,l) I psi (IMAGE f Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(m:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`; `IMAGE (f:B->B) Q`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[artin_local_value; artin_unramified_at] THEN
  ABBREV_TAC
   `Q1 = @Q'. prime_ideal (ring_of_integers l) Q' /\
              IMAGE I (IMAGE (f:B->B) Q) SUBSET Q'` THEN
  ABBREV_TAC
   `Q0 = @Q'. prime_ideal (ring_of_integers l) Q' /\
              IMAGE I (Q:B->bool) SUBSET Q'` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `Q:B->bool`; `Q0:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `s:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q0:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(Q:B->bool) SUBSET Q0 /\ Q SUBSET ring_carrier m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE I (Q:B->bool) SUBSET Q0` THEN REWRITE_TAC[IMAGE_I];
      ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET;
                    SUBSET_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE I (IMAGE (f:B->B) Q) SUBSET IMAGE (s:B->B) Q0`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `q:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `q:B` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(m:B ring,l:B ring) I
                   (ring_of_integers l) Q0) = {I} /\
    group_carrier(inertia_group(m,l) I (ring_of_integers l) Q1) = {I} /\
    group_carrier(inertia_group(m,l) I (ring_of_integers l)
                   (IMAGE (s:B->B) Q0)) = {I}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `Q:B->bool`; EXISTS_TAC `IMAGE (f:B->B) Q`;
      EXISTS_TAC `IMAGE (f:B->B) Q`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `f:B->B`; `s:B->B`; `Q:B->bool`;
    `Q0:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONJUGATE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `m:B ring`; `l:B ring`; `IMAGE (f:B->B) Q`;
    `IMAGE (s:B->B) Q0`; `Q1:B->bool`]
   NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(psi:(B->B)->complex) I = Cx(&1) /\
    (s:B->B) o I o inverse s = I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`psi:(B->B)->complex`; `galois_group(m:B ring,l:B ring) I`;
        `unit_group complex_ring`] GROUP_HOMOMORPHISM_OF_ID) THEN
      ASM_REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; GALOIS_GROUP];
      MP_TAC(ISPECL [`I:B->B`; `s:B->B`; `k:B ring`; `l:B ring`]
        GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2]);;

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (psi:(B->B)->complex)
    (f:B->B) (s:B->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
    (chi':((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
    t t'.
        number_field m /\ number_field l /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\ abelian_group(galois_group(m,l) I) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi /\
        f IN group_carrier(galois_group(k,m) I) /\
        s IN group_carrier(galois_group(k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        hecke_character m chi /\ FINITE t /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
             ~(Q IN t)
             ==> hecke_unramified_at m chi Q /\
                 chi(uniformizer_idele m Q) =
                 artin_local_value (m,l) I psi Q) /\
        hecke_character m chi' /\ FINITE t' /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
             ~(Q IN t')
             ==> hecke_unramified_at m chi' Q /\
                 chi'(uniformizer_idele m Q) =
                 artin_local_value (m,l) I
                   (\g. psi(s o g o inverse s)) Q)
        ==> !x. x IN group_carrier(unit_group(adele_ring m))
                ==> chi(adele_transport (m,m) f x) = chi' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`]
    IDELIC_ARTIN_RECIPROCITY_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B`
   (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(B->bool)->bool`
   (X_CHOOSE_THEN `m0:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "iner") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `FINITE {Q | IMAGE (f:B->B) Q IN (t UNION S)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (IMAGE (inverse (f:B->B))) (t UNION S)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `IMAGE (f:B->B) Q` THEN ASM_REWRITE_TAC[GSYM IMAGE_o] THEN
    MP_TAC(ISPECL [`I:B->B`; `f:B->B`; `k:B ring`; `m:B ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES_o) THEN
    SIMP_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:B ring`;
    `(chi:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) o
     adele_transport (m:B ring,m) (f:B->B)`;
    `chi':((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
    `(t' UNION S) UNION {Q | IMAGE (f:B->B) Q IN (t UNION S)}`]
   HECKE_CHARACTER_EQ_UNIFORMIZER_IDELES) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`]
      HECKE_CHARACTER_ADELE_TRANSPORT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `f:B->B`; `s:B->B`;
    `psi:(B->B)->complex`; `S:(B->bool)->bool`; `Q:B->bool`]
   HCA_ARTIN_LOCAL_VALUE_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers m:B ring`; `ring_of_integers m:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `hecke_unramified_at m
      (chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
      (IMAGE (f:B->B) Q) /\
    chi(uniformizer_idele m (IMAGE f Q)) =
    artin_local_value (m:B ring,l:B ring) I psi (IMAGE f Q) /\
    hecke_unramified_at m
      (chi':((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) Q /\
    chi'(uniformizer_idele m Q) =
    artin_local_value (m,l) I (\g. psi((s:B->B) o g o inverse s)) Q`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`]
      HECKE_UNRAMIFIED_AT_ADELE_TRANSPORT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) =
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`)) THEN
  MATCH_MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`]
    HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `hecke_character (m:B ring)
     (chi:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)` THEN
  SIMP_TAC[hecke_character]);;

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE_NE = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (psi:(B->B)->complex)
    (f:B->B) (s:B->B)
    (chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
    t.
        number_field m /\ number_field l /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\ abelian_group(galois_group(m,l) I) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi /\
        f IN group_carrier(galois_group(k,m) I) /\
        s IN group_carrier(galois_group(k,l) I) /\
        (!x. x IN ring_carrier m ==> s x = f x) /\
        hecke_character m chi /\ FINITE t /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
             ~(Q IN t)
             ==> hecke_unramified_at m chi Q /\
                 chi(uniformizer_idele m Q) =
                 artin_local_value (m,l) I psi Q) /\
        (?g. g IN group_carrier(galois_group(m,l) I) /\
             ~(psi(s o g o inverse s) = psi g))
        ==> ?x. x IN group_carrier(unit_group(adele_ring m)) /\
                ~(chi(adele_transport (m,m) f x) = chi x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `f:B->B`; `s:B->B`;
    `psi:(B->B)->complex`] HCA_GALOIS_CHARACTER_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`]
    HCA_ARTIN_MAP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B`
   (X_CHOOSE_THEN `S:(B->bool)->bool`
     (X_CHOOSE_THEN `m0:B->bool` MP_TAC))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "chars" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!ps. group_homomorphism
           (galois_group(m:B ring,l:B ring) I,unit_group complex_ring) ps
         ==> hecke_character m
              (ps o (art:((B->complex)->complex)#
                         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                         ->B->B)) /\
             !Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
                 ~(Q IN S)
                 ==> hecke_unramified_at m (ps o art) Q /\
                     (ps o art)(uniformizer_idele m Q) =
                     artin_local_value (m,l) I ps Q`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `ps:(B->B)->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "chars" (MP_TAC o SPEC `ps:(B->B)->complex`) THEN
    ASM_REWRITE_TAC[finite_order_hecke_character; o_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  EXISTS_TAC
   `x:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:B ring`; `l:B ring`; `I:B->B`; `psi:(B->B)->complex`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
    `(psi:(B->B)->complex) o
     (art:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B)`;
    `t:(B->bool)->bool`; `S:(B->bool)->bool`]
   HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "loc" (MP_TAC o SPEC `psi:(B->B)->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC
     `x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `l:B ring`; `psi:(B->B)->complex`;
    `f:B->B`; `s:B->B`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
    `(\g. (psi:(B->B)->complex) ((s:B->B) o g o inverse s)) o
     (art:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->B->B)`;
    `t:(B->bool)->bool`; `S:(B->bool)->bool`]
   HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "loc" (MP_TAC o SPEC
     `\g. (psi:(B->B)->complex) ((s:B->B) o g o inverse s)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC
     `x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 7. The tower k inside m inside l on one type: the values at the   *)
(* uniformizer ideles of the primes of O_m over the primes of O_k outside a  *)
(* finite set, and at their transports under the automorphisms of m over k;  *)
(* the conjugate character.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_STRONG = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (psi:(B->B)->complex).
        number_field k /\ number_field m /\ number_field l /\
        ring_homomorphism(k,m) I /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\ abelian_group(galois_group(m,l) I) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi
        ==> ?chi s.
              finite_order_hecke_character m chi /\ FINITE s /\
              (!P. P IN s
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              FINITE {Q | prime_ideal (ring_of_integers m) Q /\
                          ~(Q = {ring_0 m}) /\
                          ~artin_unramified_at (m,l) I psi Q} /\
              (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m})
                   ==> (hecke_unramified_at m chi Q <=>
                        artin_unramified_at (m,l) I psi Q) /\
                       (artin_unramified_at (m,l) I psi Q
                        ==> chi(uniformizer_idele m Q) =
                            artin_local_value (m,l) I psi Q)) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN s) /\
                     prime_ideal (ring_of_integers m) Q /\ P SUBSET Q
                     ==> ~(Q = {ring_0 m}) /\
                         Q INTER ring_carrier(ring_of_integers k) = P /\
                         hecke_unramified_at m chi Q /\
                         chi(uniformizer_idele m Q) =
                         artin_local_value (m,l) I psi Q /\
                         artin_unramified_at (m,l) I psi Q) /\
              (!f Q. f IN group_carrier(galois_group(k,m) I) /\
                     prime_ideal (ring_of_integers m) Q /\
                     ~(Q = {ring_0 m}) /\
                     artin_unramified_at (m,l) I psi (IMAGE f Q)
                     ==> chi(adele_transport (m,m) f
                               (uniformizer_idele m Q)) =
                         artin_local_value (m,l) I psi (IMAGE f Q)) /\
              (!f s chi' t'.
                     f IN group_carrier(galois_group(k,m) I) /\
                     s IN group_carrier(galois_group(k,l) I) /\
                     (!x. x IN ring_carrier m ==> s x = f x) /\
                     hecke_character m chi' /\ FINITE t' /\
                     (!Q. prime_ideal (ring_of_integers m) Q /\
                          ~(Q = {ring_0 m}) /\ ~(Q IN t')
                          ==> hecke_unramified_at m chi' Q /\
                              chi'(uniformizer_idele m Q) =
                              artin_local_value (m,l) I
                                (\g. psi(s o g o inverse s)) Q)
                     ==> !x. x IN group_carrier(unit_group(adele_ring m))
                             ==> chi(adele_transport (m,m) f x) = chi' x) /\
              (!f s. f IN group_carrier(galois_group(k,m) I) /\
                     s IN group_carrier(galois_group(k,l) I) /\
                     (!x. x IN ring_carrier m ==> s x = f x) /\
                     (?g. g IN group_carrier(galois_group(m,l) I) /\
                          ~(psi(s o g o inverse s) = psi g))
                     ==> ?x. x IN group_carrier(unit_group(adele_ring m)) /\
                             ~(chi(adele_transport (m,m) f x) = chi x)) /\
              IMAGE chi (group_carrier(unit_group(adele_ring m))) =
              IMAGE psi (group_carrier(galois_group(m,l) I)) /\
              ((!x. x IN group_carrier(unit_group(adele_ring m))
                    ==> chi x = Cx(&1)) <=>
               (!g. g IN group_carrier(galois_group(m,l) I)
                    ==> psi g = Cx(&1))) /\
              (!y. y IN group_carrier(unit_group(adele_ring l))
                   ==> chi(idelic_norm (m,l) I y) = Cx(&1)) /\
              (!x. ring_unit (adele_ring m) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers m)) /\
                   (!g. g IN real_embeddings m ==> &0 < Re(FST x g))
                   ==> chi x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`; `psi:(B->B)->complex`]
    HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `chi:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sharp" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "hecke_unramified_at")) (concl th))) THEN
  ABBREV_TAC
   `t = {Q | prime_ideal (ring_of_integers(m:B ring)) Q /\
             ~(Q = {ring_0 m}) /\
             ~artin_unramified_at (m,l:B ring) I psi Q}` THEN
  SUBGOAL_THEN
   `(!Q. Q IN t
         ==> prime_ideal (ring_of_integers(m:B ring)) Q /\
             ~(Q = {ring_0 m})) /\
    (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
         ~(Q IN t)
         ==> hecke_unramified_at m chi Q /\
             chi(uniformizer_idele m Q) =
             artin_local_value (m,l:B ring) I psi Q /\
             artin_unramified_at (m,l) I psi Q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    USE_THEN "sharp" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_character (m:B ring)
     (chi:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) /\
    (!Q. prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
         ~(Q IN t)
         ==> hecke_unramified_at m chi Q /\
             chi(uniformizer_idele m Q) =
             artin_local_value (m,l:B ring) I psi Q)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chr")) THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `finite_order_hecke_character (m:B ring)
         (chi:((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)`
      THEN SIMP_TAC[finite_order_hecke_character];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers(k:B ring)) P /\
         ~(P = {ring_0 k}) /\
         ?Q:B->bool. Q IN t /\ P SUBSET Q}` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!P Q. prime_ideal (ring_of_integers(k:B ring)) P /\
          ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers(m:B ring)) Q /\ P SUBSET Q
          ==> ~(Q = {ring_0 m}) /\
              {a | a IN ring_carrier k /\ a IN Q} = P`
  (LABEL_TAC "above") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `m:B ring`; `P:B->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0 k}) /\
          ~(P IN {P | prime_ideal (ring_of_integers(k:B ring)) P /\
                      ~(P = {ring_0 k}) /\
                      ?Q:B->bool. Q IN t /\ P SUBSET Q}) /\
          prime_ideal (ring_of_integers m) Q /\ P SUBSET Q
          ==> ~(Q = {ring_0 m}) /\
              Q INTER ring_carrier(ring_of_integers k) = P /\
              hecke_unramified_at m chi Q /\
              chi(uniformizer_idele m Q) =
              artin_local_value (m,l:B ring) I psi Q /\
              artin_unramified_at (m,l) I psi Q`
  (LABEL_TAC "tow") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "above" (MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:B ring` RING_OF_INTEGERS_SUBSET) THEN
      MP_TAC(ISPECL [`ring_of_integers k:B ring`; `P:B->bool`]
        PRIME_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `{a | a IN ring_carrier(k:B ring) /\ a IN Q} = P` THEN
      SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q:B->bool. {a | a IN ring_carrier(k:B ring) /\ a IN Q}) t` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "above" (MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET]; SIMP_TAC[]];
    SIMP_TAC[IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `Q:B->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`; `f:B->B`;
                   `{}:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_GALOIS_IMAGE_PRIME_ABOVE) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; EMPTY_SUBSET] THEN STRIP_TAC THEN
    USE_THEN "sharp" (MP_TAC o SPEC `IMAGE (f:B->B) Q`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
      (uniformizer_idele m (IMAGE (f:B->B) Q))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`]
      HECKE_CHARACTER_TRANSPORT_UNIFORMIZER_IDELE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:B ring)
       (chi:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)` THEN
    SIMP_TAC[finite_order_hecke_character; hecke_character];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:B ring`; `m:B ring`; `l:B ring`; `psi:(B->B)->complex`;
      `f:B->B`; `s:B->B`]
     HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE) THEN
    MAP_EVERY EXISTS_TAC [`t:(B->bool)->bool`; `t':(B->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:B ring`; `m:B ring`; `l:B ring`; `psi:(B->B)->complex`;
      `f:B->B`; `s:B->B`]
     HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_CONJUGATE_NE) THEN
    EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]]);;

let HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER = prove
 (`!(k:B ring) (m:B ring) (l:B ring) (psi:(B->B)->complex).
        number_field k /\ number_field m /\ number_field l /\
        ring_homomorphism(k,m) I /\ ring_homomorphism(m,l) I /\
        galois_extension(m,l) I /\ abelian_group(galois_group(m,l) I) /\
        group_homomorphism(galois_group(m,l) I,unit_group complex_ring) psi
        ==> ?chi s.
              finite_order_hecke_character m chi /\ FINITE s /\
              !P Q. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(P IN s) /\
                    prime_ideal (ring_of_integers m) Q /\
                    Q INTER ring_carrier(ring_of_integers k) = P
                    ==> hecke_unramified_at m chi Q /\
                        chi(uniformizer_idele m Q) =
                        artin_local_value (m,l) I psi Q /\
                        artin_unramified_at (m,l) I psi Q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER_STRONG) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "tow") (K ALL_TAC))))))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
  REMOVE_THEN "tow" (MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[INTER_SUBSET]; SIMP_TAC[]]);;

the_interface := heckecharartin_saved_interface;;
