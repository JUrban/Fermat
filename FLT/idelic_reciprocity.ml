(* ========================================================================= *)
(* Idelic Artin reciprocity for cyclic extensions. For a cyclic extension    *)
(* l/k of number fields, some epimorphism art from the ideles of k onto      *)
(* Gal(l/k) has kernel exactly NG = k^x N(I_l), and for some finite set S of *)
(* primes containing the ramified ones and some modulus m0 supported in S,   *)
(* art agrees with the Frobenius map art_S outside S on the ideles adjusted  *)
(* for m0 (IDELIC_ARTIN_MAP_CYCLIC). The proof counts on                     *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS. Write J for the adjusted ideles.    *)
(* Then J INTER ker art_S lies in J INTER NG by                              *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS, and both have index [l:k] in J      *)
(* (IDELE_ADJUSTER_FROBENIUS_INDEX, IDELE_ADJUSTER_NORM_INDEX), so they are  *)
(* equal (NORMAL_SUBGROUP_QUOTIENT_HAS_SIZE_EQ). So art(u) = art_S(x), for   *)
(* any x in J with u/x principal, is well defined; it is onto by             *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE, and its kernel is NG.        *)
(*                                                                           *)
(* The norm quotient of the ideles of k by NG is cyclic                      *)
(* (IDELE_NORM_QUOTIENT_CYCLIC). For a cyclic extension e/k of degree [l:k]  *)
(* and a compositum m of l and e over k (only the identity of Gal(m/l) fixes *)
(* e), the base change to l of every idele of k lies in l^x N(I_m)           *)
(* (IDELE_BASECHANGE_COMPOSITUM_NORM_GROUP). Gal(m/l) embeds in Gal(e/k), so *)
(* it is cyclic (GALOIS_GROUP_COMPOSITUM_CYCLIC of FLT/idele_frobenius.ml).  *)
(* The proof writes u = a x with a in k^x and x adjusted for a modulus of k  *)
(* whose extension to l lies in the modulus of                               *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS for m/l; the base change of x is     *)
(* then adjusted for that modulus (IDELE_ADJUSTER_BASECHANGE). Its Frobenius *)
(* over m/l, restricted to e, is the Frobenius over e/k of N_{l/k} BC x      *)
(* (IDELE_FROBENIUS_OUTSIDE_RESTRICTION), which is trivial since v_P(N_{l/k} *)
(* BC x) = [l:k] v_P(x) (IDELIC_NORM_BASECHANGE_VALUATION, from the          *)
(* fundamental identity) and [l:k] = [e:k]                                   *)
(* (IDELE_FROBENIUS_OUTSIDE_BASECHANGE_NORM). So                             *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS puts BC x in l^x N(I_m). Section 1   *)
(* has the tools, section 2 IDELIC_ARTIN_MAP_CYCLIC and section 3            *)
(* IDELE_NORM_QUOTIENT_CYCLIC and IDELE_BASECHANGE_COMPOSITUM_NORM_GROUP.    *)
(*                                                                           *)
(* The file loads FLT/cyclotomic_reciprocity.ml.                             *)
(* FLT/ideleclass_fundamental.ml loads it in turn.                           *)
(* ========================================================================= *)

needs "FLT/cyclotomic_reciprocity.ml";;

(* ------------------------------------------------------------------------- *)
(* Tools: equal quotients of a chain of normal subgroups, integer sums of    *)
(* numerals, the cyclic Galois group of a compositum, valuations of the norm *)
(* of a base change, base change of adjusted ideles, and the Frobenius of    *)
(* the norm of a base change.                                                *)
(* ------------------------------------------------------------------------- *)

let NORMAL_SUBGROUP_QUOTIENT_HAS_SIZE_EQ = prove
 (`!G h k:A->bool n.
        h normal_subgroup_of G /\ k normal_subgroup_of G /\ h SUBSET k /\
        group_carrier(quotient_group G h) HAS_SIZE n /\
        group_carrier(quotient_group G k) HAS_SIZE n
        ==> h = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) subgroup_of G /\ (k:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> (@y:A. y IN right_coset G h z) IN group_carrier G /\
              right_coset G k (@y:A. y IN right_coset G h z) =
              right_coset G k z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?u:A. u IN h /\ (@y:A. y IN right_coset G h z) = group_mul G u z`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(@y:A. y IN right_coset G h z) IN right_coset G h z`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN
        ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
        REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
        SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_RID; GROUP_INV] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`group_carrier(quotient_group G (h:A->bool))`;
                 `group_carrier(quotient_group G (k:A->bool))`;
                 `\c. right_coset G (k:A->bool) (@y:A. y IN c)`]
    SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN EXISTS_TAC `z:A` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`right_coset G (h:A->bool) x`; `h:A->bool`]) THEN
  SUBGOAL_THEN `right_coset G (h:A->bool) (group_id G) = h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[GROUP_ID];
      SUBGOAL_THEN `right_coset G (k:A->bool) x = k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(x:A) IN group_carrier G`))) THEN
      REWRITE_TAC[ASSUME `right_coset G (k:A->bool) x = k`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (SPEC `G:A group` GROUP_ID)))
          THEN
      REWRITE_TAC[
        ASSUME `right_coset G (h:A->bool) (group_id G) = h`;
        MATCH_MP RIGHT_COSET_ID (MATCH_MP SUBGROUP_OF_IMP_SUBSET
          (ASSUME `(k:A->bool) subgroup_of G`))] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]]);;

let ISUM_INT_OF_NUM = prove
 (`!s (f:K->num). FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; GSYM INT_OF_NUM_ADD]);;

let IDELIC_NORM_BASECHANGE_VALUATION = prove
 (`!k:A ring l:B ring h x p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN group_carrier(unit_group(adele_ring k)) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) p
             (SND(idelic_norm (k,l) h (adele_transport (k,l) h x))) =
            &(extension_degree(k,l) h) *
            finite_adele_valuation (ring_of_integers k) p (SND x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
       (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) /\
    ring_unit (finite_adele_ring (ring_of_integers l))
     (finite_adele_transport (ring_of_integers k,ring_of_integers l) (h:A->B)
       (SND(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (adele_ring k)
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) /\
      ring_unit (adele_ring l) (adele_transport (k,l) (h:A->B)
          (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)))`
    MP_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [UNDISCH_TAC
           `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)) IN group_carrier(unit_group(adele_ring k))` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
        DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
        ASM_SIMP_TAC[ring_monomorphism]];
      SPEC_TAC(`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`,`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_transport; adele_ring;
                  RING_UNIT_PROD_RING] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q
        ==> finite_adele_valuation (ring_of_integers l) Q
             (finite_adele_transport (ring_of_integers k,ring_of_integers l) h
               (SND(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                   A->bool)->bool)))) =
            &(ramification_index (ring_of_integers k,ring_of_integers l) h Q) *
            finite_adele_valuation (ring_of_integers k) p (SND x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `p:A->bool`)) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `p:A->bool`]
      IDELE_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[finite_adele_valuation; finite_adele_transport; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[idelic_norm; adele_transport] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `finite_adele_transport (ring_of_integers k,ring_of_integers l)
                   (h:A->B) (SND(x:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)))`;
                 `p:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FINITE {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET
       Q}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM ISUM_INT_OF_NUM] THEN
  REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_MUL_AC]);;

let IDELE_ADJUSTER_BASECHANGE = prove
 (`!k:A ring l:B ring h n x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_ideal (ring_of_integers k) n /\ ~(n = {ring_0 k}) /\
        idele_adjuster k n x (ring_1 k)
        ==> idele_adjuster l (ideal_generated (ring_of_integers l) (IMAGE h n))
             (adele_transport (k,l) h x) (ring_1 l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d /\ e ==> f ==> g`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
    (n:A->bool) SUBSET ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `N = ideal_generated (ring_of_integers l) (IMAGE (h:A->B) n)` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers l) (N:B->bool) /\
    IMAGE (h:A->B) n SUBSET N /\ ~(N = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "N" THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `IMAGE (h:A->B) n`]
        IDEAL_GENERATED_SUBSET_CARRIER) THEN
      MATCH_MP_TAC(SET_RULE
       `(s:B->bool) SUBSET c ==> c INTER s SUBSET t ==> s SUBSET t`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers k:A ring` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(n:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `?c:A. c IN n /\ ~(c = ring_0 k)` STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:A->bool`]
          IN_RING_IDEAL_0) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        UNDISCH_TAC `~(n = {ring_0(k:A ring)})` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
        UNDISCH_TAC `(n:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
        UNDISCH_TAC `(c:A) IN n` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
          RING_UNIT_HOMOMORPHIC_IMAGE) THEN
        ASM_SIMP_TAC[FIELD_UNIT];
        UNDISCH_TAC `IMAGE (h:A->B) n SUBSET N` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
        SET_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE (ASSUME `number_field(k:A ring)`);
              MATCH_MP IDELE_ADJUSTER_ONE (ASSUME `number_field(l:B ring)`)]
                  THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_SIMP_TAC[ring_monomorphism];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:A->bool) SUBSET p` ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(n:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `(N:B->bool) SUBSET Q` THEN
        UNDISCH_TAC `IMAGE (h:A->B) n SUBSET N` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `p:A->bool`]
      IDELE_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `n:A->bool`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "dedekind_valuation"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
     `SND(adele_transport (k,l) (h:A->B)
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))) Q = adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (l:B ring)) (h:A->B) p Q (SND x p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[adele_transport; finite_adele_transport; RESTRICTION;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q:B->bool`; `p:A->bool`; `SND
                       (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) p`]
      DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
    SUBGOAL_THEN `ring_homomorphism(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) Q)) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B) p Q)`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    ASM_CASES_TAC `SND
        (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) p = ring_1(fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) p))` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1
         THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
         Q)) (adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (l:B ring)) (h:A->B) p Q (SND
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) p)) (ring_1(fraction_ring(adic_completion_ring (ring_of_integers
         (l:B ring)) Q))) =
      adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
          (l:B ring)) (h:A->B) p Q (ring_sub (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) p)) (SND x p)
          (ring_1(fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) p))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) p)`; `fraction_ring(adic_completion_ring (ring_of_integers (l:B
         ring)) Q)`; `adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (l:B ring)) (h:A->B) p Q`]
         RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) p)`; `fraction_ring(adic_completion_ring (ring_of_integers (l:B
          ring)) Q)`; `adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (h:A->B) p Q`] RING_HOMOMORPHISM_1)
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q:B->bool`; `p:A->bool`;
                   `ring_sub (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) p)) (SND
                       (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) p)
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) p)))`]
      DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q:B->bool`; `n:A->bool`]
      IDEAL_VALUATION_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS];
    X_GEN_TAC `g:B->complex` THEN REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[adele_transport; infinite_adele_transport; RESTRICTION] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `real_embeddings (k:A ring)`)) (concl th))) THEN
    REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[RESTRICTION; o_THM] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]]);;

let IDELE_FROBENIUS_OUTSIDE_BASECHANGE_NORM = prove
 (`!k:A ring l:B ring e:C ring h f S x.
        number_field k /\ number_field l /\ number_field e /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(k,e) f /\
        galois_extension(k,e) f /\
        extension_degree(k,e) f = extension_degree(k,l) h /\
        x IN group_carrier(unit_group(adele_ring k))
        ==> idele_frobenius_outside (k,e) f S
             (idelic_norm (k,l) h (adele_transport (k,l) h x)) =
            group_id(galois_group(k,e) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(k,e) (f:A->C))) =
    extension_degree(k,l) (h:A->B) /\
    FINITE(group_carrier(galois_group(k,e) f))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`] NUMBER_FIELD_TOWER_LAW)
       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    UNDISCH_TAC
     `extension_degree(k,e) (f:A->C) = extension_degree(k,l) (h:A->B)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  REWRITE_TAC[idele_frobenius_outside] THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`; `p:A->bool`]
    IDELIC_NORM_BASECHANGE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `Q0 = @Q. prime_ideal (ring_of_integers e) Q /\ IMAGE (f:A->C) p SUBSET Q`
       THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers e) Q0 /\ IMAGE (f:A->C) p SUBSET Q0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->C`; `k:A ring`; `e:C ring`; `p:A->bool`; `Q0:C->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_POW] THEN
  MATCH_MP_TAC(MESON[GROUP_ZPOW_ID]
   `(x:C->C) = group_id (G:(C->C)group)
    ==> group_zpow G x n = group_id G`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
  MATCH_MP_TAC GROUP_POW_GROUP_ORDER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The idelic Artin map of a cyclic extension.                               *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> ?art. group_epimorphism(unit_group(adele_ring k),galois_group(k,l)
            h)
                   art /\
                  {x | x IN group_carrier(unit_group(adele_ring k)) /\
                       art x = group_id(galois_group(k,l) h)} =
                  group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))) /\
                  ?S m0. FINITE S /\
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
                         !x. idele_adjuster k m0 x (ring_1 k)
                             ==> art x = idele_frobenius_outside (k,l) h S x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  (* the ramified primes *)
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(weakly_unramified (ring_of_integers k,ring_of_integers l)
                                 (h:A->B) P)}`
                 THEN
  SUBGOAL_THEN
   `FINITE(S:(A->bool)->bool) /\
    (!P. P IN S
         ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
    (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S) /\
           prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q
           ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
               {I})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC (prove
        (`!k:A ring l:B ring h.
            field k /\ number_field l /\ ring_homomorphism(k,l) h
            ==> FINITE
                 {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      ~weakly_unramified
                        (ring_of_integers k,ring_of_integers l) h p}`,
         REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
         EXISTS_TAC
          `{p | prime_ideal (ring_of_integers k) p /\
                ~(p = {ring_0 k}) /\
                ~unramified (ring_of_integers k,ring_of_integers l)
                            (h:A->B) p}` THEN
         ASM_SIMP_TAC[FINITE_RAMIFIED] THEN
         REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
         MESON_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED])) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                     `Q:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `weakly_unramified (ring_of_integers k,ring_of_integers l) (h:A->B) P`
      MP_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[weakly_unramified] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* the modulus m0 *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `U = unit_group(adele_ring (k:A ring))` THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m0 x (ring_1 k)}` THEN
  ABBREV_TAC
   `NG = group_setmul U (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
                 (group_carrier(unit_group(adele_ring l))))` THEN
  ABBREV_TAC `art0 = idele_frobenius_outside (k:A ring,l:B ring) (h:A->B) S`
      THEN
  (* basic facts about U, J, NG and art0 *)
  SUBGOAL_THEN
   `abelian_group (U:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))group) /\
    J subgroup_of U /\ NG subgroup_of U /\ principal_ideles k subgroup_of U /\
    principal_ideles k SUBSET NG /\
    group_homomorphism(U,galois_group(k,l) (h:A->B)) art0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
    SUBGOAL_THEN
     `principal_ideles (k:A ring) subgroup_of unit_group(adele_ring k) /\
      IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
            (group_carrier(unit_group(adele_ring l))) subgroup_of
      unit_group(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring (l:B ring))`;
                     `unit_group(adele_ring (k:A ring))`;
                     `idelic_norm (k:A ring,l:B ring) (h:A->B)`]
        SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN EXPAND_TAC "U" THEN
      ASM_SIMP_TAC[IDELE_ADJUSTER_ONE_SUBGROUP];
      EXPAND_TAC "NG" THEN EXPAND_TAC "U" THEN MATCH_MP_TAC SUBGROUP_SETMUL THEN
      ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
      EXPAND_TAC "NG" THEN EXPAND_TAC "U" THEN
      REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `group_id(unit_group(adele_ring (k:A ring)))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
                (group_carrier(unit_group(adele_ring l))) subgroup_of
          unit_group(adele_ring k)` THEN
        EXPAND_TAC "U" THEN SIMP_TAC[subgroup_of];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
        UNDISCH_TAC
         `principal_ideles (k:A ring) subgroup_of unit_group(adele_ring k)` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[]];
      EXPAND_TAC "art0" THEN EXPAND_TAC "U" THEN
      MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* K1 = K2: the kernel of art0 on J is J INTER NG *)
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m0 x (ring_1 k) <=> x IN J`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `m0:A->bool`] IDELE_ADJUSTER_FROBENIUS_INDEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m0:A->bool`]
    IDELE_ADJUSTER_NORM_INDEX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN
       (J:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))->bool) /\
         (art0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))->B->B) x = group_id(galois_group(k,l) (h:A->B))} =
    {x | x IN J /\ x IN
        (NG:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))->bool)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_QUOTIENT_HAS_SIZE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated U (J:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool)`;
      `extension_degree(k,l) (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `abelian_group(subgroup_generated U (J:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `{x | x IN
           (J:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))->bool) /\
             (art0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))->B->B) x = group_id(galois_group(k,l) (h:A->B))}
                 =
        J INTER group_kernel(U,galois_group(k,l) h) art0`
      SUBST1_TAC THENL
       [REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        MATCH_MP_TAC SUBGROUP_OF_INTER THEN
            ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL]];
      SUBGOAL_THEN
       `{x | x IN
           (J:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))->bool) /\ x IN NG} = J INTER NG`
      SUBST1_TAC THENL
       [SET_TAC[];
        MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `NG:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`)) (concl th)
             &&
        can (find_term ((=) `art0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->B->B`)) (concl th)))
             THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `art0 (x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
                   group_id(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC] THEN
  (* every idele has a representative in J modulo principal ideles *)
  SUBGOAL_THEN
   `!u. u IN group_carrier U
        ==> ?x. x IN
            (J:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->bool) /\
                group_div U u x IN principal_ideles (k:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m0:A->bool`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] IDELE_ADJUSTER_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
         `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) IN group_carrier U` THEN
      EXPAND_TAC "U" THEN SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      DISCH_THEN(X_CHOOSE_TAC `a:A`)] THEN
    MP_TAC(ISPECL [`k:A ring`; `m0:A->bool`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `a:A`]
      IDELE_ADJUSTER_RATIO_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `adele_map k (a:A) IN principal_ideles k` ASSUME_TAC THENL
     [REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
      UNDISCH_TAC `idele_adjuster k m0
          (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) a` THEN SIMP_TAC[idele_adjuster];
      ALL_TAC] THEN
    SUBGOAL_THEN `adele_map k (a:A) IN group_carrier U` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div (adele_ring k)
         (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) (adele_map k a) =
      group_div U u (adele_map k a)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[group_div; ring_div; UNIT_GROUP];
      ALL_TAC] THEN
    EXISTS_TAC `group_div U
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) (adele_map k (a:A))` THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_div (adele_ring k)
           (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)) (adele_map k (a:A)) IN J` THEN
      EXPAND_TAC "U" THEN REWRITE_TAC[ring_div; group_div; UNIT_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div U
         (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) (group_div U u (adele_map k a)) = adele_map k (a:A)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
        [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))group`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`;
                   `group_div U
                       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) (adele_map k (a:A))`;
                   `adele_map k (a:A)`] ABELIAN_GROUP_DIV_EQ) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
                 GROUP_INV];
    ALL_TAC] THEN
  (* the kernel of art0 on J *)
  SUBGOAL_THEN
   `!z. z IN
       (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->bool)
        ==> ((art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->B->B) z = group_id(galois_group(k,l) (h:A->B)) <=>
             z IN (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool)->bool))`
  (LABEL_TAC "kereq") THENL
   [X_GEN_TAC
       `z:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `{x | x IN
         (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)->bool) /\
           (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool)->B->B) x = group_id(galois_group(k,l) (h:A->B))} =
      {x | x IN J /\ x IN
          (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->bool)}` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
        `z:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN
      (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->bool) ==> x IN group_carrier U`
  (LABEL_TAC "jsub") THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ASSUME `(J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->bool) subgroup_of U`)) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN
      (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->bool) ==> x IN group_carrier U`
  (LABEL_TAC "ngsub") THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ASSUME `(NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->bool) subgroup_of U`)) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* two representatives in J have the same Frobenius *)
  SUBGOAL_THEN
   `!u x y. u IN group_carrier U /\ x IN
       (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->bool) /\ y IN J /\
            group_div U u x IN principal_ideles (k:A ring) /\
            group_div U u y IN principal_ideles k
            ==> (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool)->B->B) x = art0 y`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC
       [`u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`; `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`;
       `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
        `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier U /\
        (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier U`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "jsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_div U
        (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) y IN principal_ideles (k:A ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
         [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))group`; `principal_ideles (k:A ring)`;
                     `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`;
                         `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`] RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
          [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))group`; `principal_ideles (k:A ring)`;
                     `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`;
                         `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`] RIGHT_COSET_EQ) THEN
      MP_TAC(ISPECL
          [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))group`; `principal_ideles (k:A ring)`;
                     `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`;
                         `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)`] RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div U
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) y IN J /\ group_div U
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) y IN NG`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `principal_ideles (k:A ring) SUBSET
            (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->bool)` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)->B->B) x IN group_carrier(galois_group(k,l) (h:A->B)) /\
      art0 y IN group_carrier(galois_group(k,l) h)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]
        (ASSUME `group_homomorphism(U,galois_group(k,l) (h:A->B))
                  (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->B->B)`))) THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
        `(art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)->B->B) x`;
                   `(art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)->B->B) y`] GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL
        [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)`] (MATCH_MP GROUP_HOMOMORPHISM_DIV
      (ASSUME `group_homomorphism(U,galois_group(k,l) (h:A->B))
                (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool)->B->B)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kereq" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `group_div U
          (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) y IN J`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the chosen representative *)
  ABBREV_TAC
   `c = \u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). @x. x IN
       (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->bool) /\
                      group_div U u x IN principal_ideles (k:A ring)` THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier U
        ==> (c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) u IN
            (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->bool) /\
            group_div U u (c u) IN principal_ideles (k:A ring)`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(MATCH_MP th
      (ASSUME `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)) IN group_carrier U`)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN
       (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->bool)
        ==> (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->B->B)
            ((c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) x) = art0 x`
  (LABEL_TAC "self") THENL
   [X_GEN_TAC
       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
        `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier U` ASSUME_TAC THENL
     [USE_THEN "jsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "key" MATCH_MP_TAC THEN EXISTS_TAC
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)` THEN
    USE_THEN "rep" (MP_TAC o SPEC
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier U
        ==> (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->B->B)
            ((c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) u) IN
            group_carrier(galois_group(k,l) (h:A->B))`
  (LABEL_TAC "img") THENL
   [X_GEN_TAC
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN DISCH_TAC THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]
      (ASSUME `group_homomorphism(U,galois_group(k,l) (h:A->B))
                (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                    A->bool)->bool)->B->B)`))) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "jsub" MATCH_MP_TAC THEN
    USE_THEN "rep" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)) IN group_carrier U`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v a b. u IN group_carrier U /\ v IN group_carrier U /\
              a IN group_carrier U /\ b IN group_carrier U /\
              group_div U u a IN principal_ideles (k:A ring) /\
              group_div U v b IN principal_ideles k
              ==> group_div U (group_mul U u v) (group_mul U a b) IN
                  principal_ideles k`
  (LABEL_TAC "hmul") THENL
   [MAP_EVERY X_GEN_TAC
       [`u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`; `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`;
       `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`; `b:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `principal_ideles (k:A ring) normal_subgroup_of U`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL
        [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))group`; `principal_ideles (k:A ring)`;
                   `group_mul U
                       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) v`; `group_mul U
                       (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)) b`]
      RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_MUL] THEN
    MP_TAC(ISPECL
        [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))group`; `principal_ideles (k:A ring)`;
                   `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                       A->bool)->bool)`;
                       `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`] RIGHT_COSET_EQ) THEN
    MP_TAC(ISPECL
        [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))group`; `principal_ideles (k:A ring)`;
                   `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                       A->bool)->bool)`;
                       `b:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  (* the Artin map *)
  EXISTS_TAC `\u.
      (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->B->B)
      ((c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) u)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
      USE_THEN "img" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
          [`u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`;
          `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)`] THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) IN group_carrier U`)) THEN
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
            `(v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) IN group_carrier U`))) THEN
      SUBGOAL_THEN
       `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)) u IN group_carrier U /\
        (c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) v IN group_carrier U`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "jsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL
          [`(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) u`;
          `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) v`]
       (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM]
        (ASSUME `group_homomorphism(U,galois_group(k,l) (h:A->B))
                  (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)->B->B)`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `group_mul U
          (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) v IN group_carrier U` ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "key" MATCH_MP_TAC THEN
      EXISTS_TAC `group_mul U
          (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) v` THEN
      USE_THEN "rep" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `group_mul U
            (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) v IN group_carrier U`)]) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        USE_THEN "hmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
        USE_THEN "img" ACCEPT_TAC;
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                       `m0:A->bool`]
          IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ASSUME
         `{x | idele_adjuster (k:A ring) m0 x (ring_1 k)} =
             (J:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool)->bool)`;
                    ASSUME
         `idele_frobenius_outside (k:A ring,l:B ring) (h:A->B) S =
          (art0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool)->B->B)`] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN BETA_TAC THEN
        X_GEN_TAC
            `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)` THEN DISCH_TAC THEN EXISTS_TAC
            `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "self" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "jsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)` THEN
    ASM_CASES_TAC
        `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier U` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "rep" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) IN group_carrier U`))) THEN
      SUBGOAL_THEN
          `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) u IN group_carrier U` ASSUME_TAC THENL
       [USE_THEN "jsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "kereq" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) u IN J`)]) THEN
      SUBGOAL_THEN `group_div U
          (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) (c u) IN
          (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->bool)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `principal_ideles (k:A ring) SUBSET
           (NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->bool)` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
          [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))group`;
          `NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->bool`;
          `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      MP_TAC(ISPECL
          [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))group`;
          `NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->bool`;
          `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) u`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      MP_TAC(ISPECL
          [`U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))group`;
          `NG:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->bool`;
          `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)`;
                     `(c:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)->((A->complex)->complex)#((A->
                         bool)->(num->A->bool)#(num->A->bool)->bool)) u`]
                         RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_TAC THEN UNDISCH_TAC
          `~((u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)) IN group_carrier U)` THEN
      REWRITE_TAC[] THEN USE_THEN "ngsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC [`S:(A->bool)->bool`; `m0:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm quotient is cyclic, and base change into the norm group of a     *)
(* compositum.                                                               *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_QUOTIENT_CYCLIC = prove
 (`!k:A ring e:B ring f.
        number_field k /\ number_field e /\ ring_homomorphism(k,e) f /\
        galois_extension(k,e) f /\ cyclic_group(galois_group(k,e) f)
        ==> cyclic_group(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,e) f)
                      (group_carrier(unit_group(adele_ring e))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:B ring`; `f:A->B`] IDELIC_ARTIN_MAP_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `art:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)))) THEN
  REWRITE_TAC[GSYM group_kernel] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY o
    MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[]);;

let IDELE_BASECHANGE_COMPOSITUM_NORM_GROUP = prove
 (`!k:A ring l:B ring e:C ring m:D ring h f j g u.
        number_field k /\ number_field l /\ number_field e /\
        number_field m /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(k,e) f /\
        ring_homomorphism(l,m) j /\ ring_homomorphism(e,m) g /\
        (!x. x IN ring_carrier k ==> g(f x) = j(h x)) /\
        galois_extension(k,l) h /\ galois_extension(k,e) f /\
        cyclic_group(galois_group(k,e) f) /\
        extension_degree(k,e) f = extension_degree(k,l) h /\
        galois_extension(l,m) j /\
        (!s. s IN group_carrier(galois_group(l,m) j) /\
             (!y. y IN ring_carrier e ==> s(g y) = g y)
             ==> s = group_id(galois_group(l,m) j)) /\
        u IN group_carrier(unit_group(adele_ring k))
        ==> adele_transport (k,l) h u IN
            group_setmul (unit_group(adele_ring l)) (principal_ideles l)
             (IMAGE (idelic_norm (l,m) j)
                    (group_carrier(unit_group(adele_ring m))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:D ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group(l,m) (j:B->D))` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_COMPOSITUM_CYCLIC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `e:C ring`; `h:A->B`; `f:A->C`;
                          `g:C->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(galois_group(k,e) (f:A->C)) /\
    abelian_group(galois_group(l,m) (j:B->D))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  (* S: the primes of k ramified in e or below a prime of l ramified in m *)
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             (~weakly_unramified (ring_of_integers k,ring_of_integers e)
                                 (f:A->C) P \/
              ?Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                  ~weakly_unramified (ring_of_integers l,ring_of_integers m)
                    (j:B->D) Q /\
                  P = {a | a IN ring_carrier(ring_of_integers k) /\
                           (h:A->B) a IN Q})}` THEN
  SUBGOAL_THEN
   `FINITE(S:(A->bool)->bool) /\
    (!P. P IN S
         ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
    (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S) /\
           prime_ideal (ring_of_integers e) Q /\ IMAGE (f:A->C) P SUBSET Q
           ==> group_carrier(inertia_group(k,e) f (ring_of_integers e) Q) =
               {I})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~weakly_unramified (ring_of_integers k,ring_of_integers e)
                                (f:A->C) P}
        UNION
        IMAGE (\Q. {a | a IN ring_carrier(ring_of_integers k) /\
                        (h:A->B) a IN Q})
         {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
              ~weakly_unramified (ring_of_integers l,ring_of_integers m)
                (j:B->D) Q}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
         [MATCH_MP_TAC (prove
            (`!k:A ring l:B ring h.
                field k /\ number_field l /\ ring_homomorphism(k,l) h
                ==> FINITE
                     {p | prime_ideal (ring_of_integers k) p /\
                          ~(p = {ring_0 k}) /\
                          ~weakly_unramified
                            (ring_of_integers k,ring_of_integers l) h p}`,
             REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
             EXISTS_TAC
              `{p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k}) /\
                    ~unramified (ring_of_integers k,ring_of_integers l)
                                (h:A->B) p}` THEN
             ASM_SIMP_TAC[FINITE_RAMIFIED] THEN
             REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
             MESON_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED])) THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC (prove
             (`!k:A ring l:B ring h.
                 field k /\ number_field l /\ ring_homomorphism(k,l) h
                 ==> FINITE
                      {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k}) /\
                           ~weakly_unramified
                             (ring_of_integers k,ring_of_integers l) h p}`,
              REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
              EXISTS_TAC
               `{p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                     ~unramified (ring_of_integers k,ring_of_integers l)
                                 (h:A->B) p}` THEN
              ASM_SIMP_TAC[FINITE_RAMIFIED] THEN
              REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
              MESON_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED])) THEN
          ASM_REWRITE_TAC[]];
        EXPAND_TAC "S" THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
        SMT_TAC[]];
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM];
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A->C`; `k:A ring`; `e:C ring`; `P:A->bool`;
                     `Q:C->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `weakly_unramified (ring_of_integers k,ring_of_integers e) (f:A->C) P`
      MP_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[weakly_unramified] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* S': the primes of l above S *)
  ABBREV_TAC
   `S' = {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
              {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}
              IN S}` THEN
  SUBGOAL_THEN
   `FINITE(S':(B->bool)->bool) /\
    (!Q. Q IN S'
         ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
    (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
         ==> (Q IN S' <=>
              {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}
              IN S)) /\
    (!Q R. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
           ~(Q IN S') /\
           prime_ideal (ring_of_integers m) R /\ IMAGE (j:B->D) Q SUBSET R
           ==> group_carrier(inertia_group(l,m) j (ring_of_integers m) R) =
               {I})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             ({a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}
              IN S \/
              ring_of_num l 1 IN Q)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NUMBER_FIELD_FINITE_PRIMES_OVER THEN
        ASM_REWRITE_TAC[ARITH_EQ];
        EXPAND_TAC "S'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SMT_TAC[]];
      EXPAND_TAC "S'" THEN SIMP_TAC[IN_ELIM_THM];
      EXPAND_TAC "S'" THEN SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`Q:B->bool`; `R:D->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `m:D ring`; `Q:B->bool`;
                     `R:D->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `weakly_unramified (ring_of_integers l,ring_of_integers m) (j:B->D) Q`
      MP_TAC THENL
       [ASM_CASES_TAC
         `weakly_unramified (ring_of_integers l,ring_of_integers m)
                            (j:B->D) Q` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((Q:B->bool) IN S')` THEN EXPAND_TAC "S'" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
          NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `Q:B->bool` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[weakly_unramified] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS for m/l *)
  MP_TAC(ISPECL [`l:B ring`; `m:D ring`; `j:B->D`; `S':(B->bool)->bool`]
    IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:B->bool` STRIP_ASSUME_TAC) THEN
  (* a modulus of k whose extension lies in m0 *)
  SUBGOAL_THEN `?c:int. ~(c = &0) /\ ring_of_int l c IN (m0:B->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_IDEAL_INTEGER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN m0}` THEN
  SUBGOAL_THEN
   `(ring_char(k:A ring) = 0 /\ ring_char(l:B ring) = 0) /\
    ring_homomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
    ring_of_int k c IN (n:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[number_field]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (n:A->bool) /\ ~(n = {ring_0 k}) /\
    ideal_generated (ring_of_integers l) (IMAGE (h:A->B) n) SUBSET m0 /\
    ring_ideal (ring_of_integers l)
     (ideal_generated (ring_of_integers l) (IMAGE (h:A->B) n)) /\
    ~(ideal_generated (ring_of_integers l) (IMAGE (h:A->B) n) = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers l:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_int k c IN s`) THEN
      ASM_REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[];
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. ring_of_int l c IN s`) THEN
      REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `IMAGE (h:A->B) n`]
        IDEAL_GENERATED_SUBSET_CARRIER) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; IN_IMAGE] THEN
      EXISTS_TAC `ring_of_int k c:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* u = a x with x adjusted for n *)
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] IDELE_ADJUSTER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
        `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier(unit_group(adele_ring k))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_TAC `a:A`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`; `a:A`]
    IDELE_ADJUSTER_RATIO_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = ring_div (adele_ring k)
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (adele_map k (a:A))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ ~(a = ring_0 k) /\
    ring_unit (adele_ring k)
        (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `idele_adjuster k n
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (a:A)` THEN
    UNDISCH_TAC `idele_adjuster k n
        (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) (ring_1 k)` THEN
    SIMP_TAC[idele_adjuster];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (adele_map k (a:A)) /\ ring_unit l ((h:A->B) a)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_SIMP_TAC[FIELD_UNIT];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  (* the norm group of m/l *)
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring l)) (principal_ideles l)
          (IMAGE (idelic_norm (l,m) (j:B->D))
                 (group_carrier(unit_group(adele_ring m))))` THEN
  SUBGOAL_THEN
   `(NG:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
       bool)->bool) subgroup_of unit_group(adele_ring l) /\
    principal_ideles l SUBSET NG`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `principal_ideles (l:B ring) subgroup_of unit_group(adele_ring l) /\
      IMAGE (idelic_norm (l,m) (j:B->D))
            (group_carrier(unit_group(adele_ring m))) subgroup_of
      unit_group(adele_ring l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring (m:D ring))`;
                     `unit_group(adele_ring (l:B ring))`;
                     `idelic_norm (l:B ring,m:D ring) (j:B->D)`]
        SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "NG" THEN MATCH_MP_TAC SUBGROUP_SETMUL THEN
      ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
      EXPAND_TAC "NG" THEN REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
      X_GEN_TAC
          `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
          bool)` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool)`; `group_id(unit_group(adele_ring (l:B ring)))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `IMAGE (idelic_norm (l,m) (j:B->D))
                (group_carrier(unit_group(adele_ring m))) subgroup_of
          unit_group(adele_ring l)` THEN
        SIMP_TAC[subgroup_of];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
        UNDISCH_TAC
         `principal_ideles (l:B ring) subgroup_of unit_group(adele_ring l)` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  (* BC x is adjusted for m0 *)
  SUBGOAL_THEN
   `idele_adjuster l m0 (adele_transport (k,l) (h:A->B) x) (ring_1 l) /\
    adele_transport (k,l) h x IN group_carrier(unit_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDELE_ADJUSTER_SUBSET THEN
      EXISTS_TAC `ideal_generated (ring_of_integers l) (IMAGE (h:A->B) n)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_ADJUSTER_BASECHANGE THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[idele_adjuster; UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* its Frobenius over m/l is trivial *)
  SUBGOAL_THEN
   `idele_frobenius_outside (l,m) (j:B->D) S'
     (adele_transport (k,l) (h:A->B) x) = I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `l:B ring`; `m:D ring`; `f:A->C`;
                   `j:B->D`; `h:A->B`; `g:C->D`; `S:(A->bool)->bool`;
                   `S':(B->bool)->bool`; `adele_transport (k,l) (h:A->B) x`]
      IDELE_FROBENIUS_OUTSIDE_RESTRICTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:C ring`; `h:A->B`; `f:A->C`;
                   `S:(A->bool)->bool`;
                       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)`]
      IDELE_FROBENIUS_OUTSIDE_BASECHANGE_NORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; I_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `idele_frobenius_outside (l,m) (j:B->D) S'
       (adele_transport (k,l) (h:A->B) x) = group_id(galois_group(l,m) j)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        let t = concl th in
        is_forall t &&
        (let _, b = strip_forall t in
         is_imp b && is_eq(snd(dest_imp b)) &&
         is_var(lhs(snd(dest_imp b))) &&
         type_of(lhs(snd(dest_imp b))) = `:D->D`))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `m:D ring`; `j:B->D`; `S':(B->bool)->bool`]
        IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC] THEN
  (* so BC x is in the norm group, and so is BC u *)
  SUBGOAL_THEN `adele_transport (k,l) (h:A->B) x IN
      (NG:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool)->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "idele_frobenius_outside"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
       =
    group_mul (unit_group(adele_ring k)) (adele_map k (a:A)) x`
  SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN
    SUBGOAL_THEN
     `ring_div (adele_ring k)
         (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) (adele_map k (a:A)) =
      group_div (unit_group(adele_ring k)) u (adele_map k a)`
    SUBST1_TAC THENL [REWRITE_TAC[group_div; ring_div; UNIT_GROUP]; ALL_TAC]
        THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM] THEN
    UNDISCH_TAC
        `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) IN group_carrier(unit_group(adele_ring k))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (k,l) (h:A->B)
     (group_mul (unit_group(adele_ring k)) (adele_map k (a:A)) x) =
    group_mul (unit_group(adele_ring l)) (adele_map l (h a))
     (adele_transport (k,l) h x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(a:A) IN ring_carrier k`))]) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "adele_map"
                                 with Failure _ -> false)) (concl th) &&
        not(can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                                     with Failure _ -> false)) (concl th))))
                                        THEN
    REWRITE_TAC[UNIT_GROUP] THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_ring(l:B ring)`;
                   `adele_transport (k,l) (h:A->B)`] RING_HOMOMORPHISM_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `principal_ideles (l:B ring) SUBSET NG` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;
