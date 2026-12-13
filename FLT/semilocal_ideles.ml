(* ========================================================================= *)
(* Semi-local ideles and characters of an extension l of k at a place v of   *)
(* k. In the proof of EXISTS_HECKE_CHARACTER_PRIME_FIBRE_LOCAL_CHARACTER the *)
(* local lemmas ad190_fab_local, ad190_rh_fab, ad190_iab, ad190_fab and      *)
(* ad190_adele_bc are copies of FLT/first_inequality.ml                      *)
(* (FINITE_ADELE_BASECHANGE_LOCAL .. ADELE_BASECHANGE) and                   *)
(* ad189_reindex_finite is a copy of its                                     *)
(* CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX_FINITE, kept local to keep that *)
(* file's closure out. In the proof of                                       *)
(* EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_PRODUCT the local lemmas        *)
(* ad193_r0, ad193_sub, ad193_unit and ad193_fsp are copies of the local     *)
(* lemmas of HECKE_LOCAL_CHARACTER_PROD_NEG_ONE (FLT/heckechar.ml), kept     *)
(* local to keep the top-level names unchanged.                              *)
(*                                                                           *)
(* Here k:A ring and l:B ring are number fields, h:A->B embeds k in l, p is  *)
(* a nonzero prime of O_k and v:A->real an infinite place of k as in         *)
(* infinite_places. L (x)_K K_p is completion_fibre (k,l) h p of             *)
(* FLT/adele_basechange.ml, the product of the K_P over the P above p.       *)
(*                                                                           *)
(* Contents.                                                                 *)
(* Definitions:                                                              *)
(*   prime_fibre            the primes P of O_l above p;                     *)
(*   places_over            complex embeddings of l over v;                  *)
(*   arch_completion_fibre  the ring of the w |-> L_w over v (as in          *)
(*                          infinite_adele_ring);                            *)
(*   arch_fibre             an infinite adele restricted over v;             *)
(*   arch_semilocal_idele   the same for an idele;                           *)
(*   semilocal_idele        an idele's components over p;                    *)
(*   semilocal_character    the product of the local                         *)
(*                          characters over p;                               *)
(*   semilocal_integral_units  the z in the fibre over p                     *)
(*                          whose components z P are units of the            *)
(*                          completed O_P.                                   *)
(* Theorems:                                                                 *)
(*   COMPLETION_FIBRE_PRIME_FIBRE  completion_fibre indexed by prime_fibre;  *)
(*   FINITE_PRIME_FIBRE            finitely many primes above p;             *)
(*   PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION: for P above p,         *)
(*     the map K_p -> L_P takes a nonzero x to a unit whose valuation        *)
(*     is e(P|p) times that of x;                                            *)
(*   SEMILOCAL_IDELE_UNIT          semilocal_idele is a unit of the fibre;   *)
(*   ARCH_SEMILOCAL_IDELE_UNIT     arch_semilocal_idele is a unit;           *)
(*   SEMILOCAL_CHARACTER_MUL       semilocal_character is multiplicative;    *)
(*   PRIME_FIBRE_LOCAL_CHARACTER_IDELIC_NORM_NEG_ONE: the product over       *)
(*     the P above p of the local characters of chi o idelic_norm at -1 is   *)
(*     the local character of chi at p at (-1)^[l:k];                        *)
(*   HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW: at an unramified                *)
(*     P, the local character of chi at a unit t is chi(uniformizer_idele    *)
(*     k P) to the power v_P(t);                                             *)
(*   PRIME_FIBRE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW: if every P above          *)
(*     p has e(P|p) = 1 and chi is unramified at P, the product over the P   *)
(*     of the local characters at the images of x in K_p is the product      *)
(*     of the chi(uniformizer_idele l P) to the power v_p(x);                *)
(*   EXISTS_HECKE_CHARACTER_PRIME_FIBRE_LOCAL_CHARACTER: a Hecke             *)
(*     character chi of l gives one psi of k whose local character at p      *)
(*     is the product over the P above p of those of chi at the images       *)
(*     in L_P;                                                               *)
(*   EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_PRODUCT: for a                *)
(*     continuous character chi of the ideles of l, chi(.,1) is continuous   *)
(*     on the infinite ideles, and there is a finite set R of nonzero        *)
(*     primes of O_k such that the semi-local characters of chi at the p     *)
(*     outside R are 1 on semilocal_integral_units and, for every finite     *)
(*     S containing R and every idele t whose semi-local components off S    *)
(*     are integral units, chi t is chi(FST t,1) times the product over S    *)
(*     of the semi-local characters at the semi-local components of t;       *)
(*   ARCH_FIBRE_IDELE_ISOMORPHISM: the units of the infinite adele ring      *)
(*     of l are, as a topological group, the product over the infinite       *)
(*     places v of k of the units of arch_completion_fibre (k,l) h v, by     *)
(*     y |-> (v |-> arch_fibre (k,l) h v y);                                 *)
(*   SEMILOCAL_IDELE_COMPACT: the ideles of l whose semi-local               *)
(*     components lie in compact sets A v (v infinite) and B p (p in a       *)
(*     finite set Sf of nonzero primes), and in semilocal_integral_units     *)
(*     at the other nonzero p, form a compact set.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 14 theorems of this file are kept.   *)

needs "FLT/heckechar.ml";;
needs "FLT/adele_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let prime_fibre = new_definition
 `prime_fibre (k:A ring,l:B ring) (h:A->B) p =
        {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}`;;

let semilocal_idele = new_definition
 `semilocal_idele (k:A ring,l:B ring) (h:A->B) (p:A->bool)
     (x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) =
        RESTRICTION (prime_fibre (k,l) h p) (SND x)`;;

let semilocal_character = new_definition
 `semilocal_character (k:A ring,l:B ring) (h:A->B) chi (p:A->bool)
     (z:(B->bool)->(num->B->bool)#(num->B->bool)->bool) =
        cproduct (prime_fibre (k,l) h p)
                 (\P. hecke_local_character l chi P (z P))`;;

let semilocal_integral_units = new_definition
 `semilocal_integral_units (k:A ring,l:B ring) (h:A->B) p =
        {z | z IN ring_carrier(completion_fibre (k,l) h p) /\
             !P. P IN prime_fibre (k,l) h p
                 ==> ring_unit
                      (subring_generated
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers l) P)
                                 {a | ring_regular
                                   (adic_completion_ring (ring_of_integers l) P)
                                   a})
                               (ring_carrier
                                (adic_completion_ring (ring_of_integers l) P))))
                      (z P)}`;;

(* ------------------------------------------------------------------------- *)
(* The first properties.                                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLETION_FIBRE_PRIME_FIBRE = prove
 (`!k:A ring l:B ring h p.
        completion_fibre (k,l) h p =
        product_ring (prime_fibre (k,l) h p)
          (\P. fraction_ring(adic_completion_ring (ring_of_integers l) P))`,
  REWRITE_TAC[completion_fibre; prime_fibre]);;

let FINITE_PRIME_FIBRE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> FINITE(prime_fibre (k,l) h p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[prime_fibre] THEN
  ASM_SMT_TAC[NUMBER_FIELD_PRIMES_ABOVE]);;

let PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION = prove
 (`!k:A ring l:B ring h p P x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        P IN prime_fibre (k,l) h p /\
        x IN ring_carrier(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) p)) /\
        ~(x = ring_0(fraction_ring(adic_completion_ring
                                    (ring_of_integers k) p)))
        ==> ring_unit (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P x) /\
            dedekind_valuation
             (adic_completion_ring (ring_of_integers l) P,
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
               {a | ring_regular (adic_completion_ring (ring_of_integers l) P)
                                 a})
             (ideal_generated (adic_completion_ring (ring_of_integers l) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) P) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P x) =
            &(ramification_index (ring_of_integers k,ring_of_integers l) h P) *
            dedekind_valuation
             (adic_completion_ring (ring_of_integers k) p,
              fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) p)
                                 a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
             x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(l:B ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [field_of_fractions]) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) p)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) p)`;
        `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) P)`;
        `adic_completion_field_hom
          (ring_of_integers(k:A ring),ring_of_integers(l:B ring)) h p P`;
        `x:(num->A->bool)#(num->A->bool)->bool`]
       RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION THEN
    ASM_REWRITE_TAC[]]);;

let SEMILOCAL_IDELE_UNIT =
  let lemma_ring_unit_prod = prove
   (`!r:A ring s:B ring x.
          ring_unit (prod_ring r s) x <=> ring_unit r (FST x) /\ ring_unit
              s (SND x)`,
    REWRITE_TAC[FORALL_PAIR_THM; ring_unit; PROD_RING; IN_CROSS;
                EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
    MESON_TAC[]) in
  prove
   (`!k:A ring l:B ring h p x.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          x IN group_carrier(unit_group(adele_ring l))
          ==> semilocal_idele (k,l) h p x IN
              group_carrier(unit_group(completion_fibre (k,l) h p))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; lemma_ring_unit_prod;
                RING_UNIT_FINITE_ADELE_RING] THEN
    STRIP_TAC THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_UNIT_PRODUCT_RING;
                semilocal_idele; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[NUMBER_FIELD_PRIMES_ABOVE]);;

let SEMILOCAL_CHARACTER_MUL = prove
 (`!k:A ring l:B ring h chi p z w.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        hecke_character l chi /\
        z IN group_carrier(unit_group(completion_fibre (k,l) h p)) /\
        w IN group_carrier(unit_group(completion_fibre (k,l) h p))
        ==> semilocal_character (k,l) h chi p
             (ring_mul (completion_fibre (k,l) h p) z w) =
            semilocal_character (k,l) h chi p z *
            semilocal_character (k,l) h chi p w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; COMPLETION_FIBRE_PRIME_FIBRE;
              RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(prime_fibre (k:A ring,l:B ring) h p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_PRIME_FIBRE]; ALL_TAC] THEN
  REWRITE_TAC[semilocal_character; PRODUCT_RING] THEN
  ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`l:B ring`; `chi:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
                `P:B->bool`] HECKE_LOCAL_CHARACTER_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local characters over p at -1 and at the uniformizers, and the ideles     *)
(* at infinity of l.                                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW =
  let lemma_valuation_zpow = prove
   (`!(k:A ring) P u n.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                    u
          ==> dedekind_valuation
               (adic_completion_ring (ring_of_integers k) P,
                fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                                   a})
               (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
               (group_zpow (unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P))) u n) =
              n * dedekind_valuation
               (adic_completion_ring (ring_of_integers k) P,
                fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                                   a})
               (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
               u`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [field_of_fractions]) THEN
    SUBGOAL_THEN
     `!m. ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k)
         (P:A->bool))) u m IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers k) (P:A->bool))) /\
          ~(ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k)
              (P:A->bool))) u m = ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers k) (P:A->bool))))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_POW; FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `u IN ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers
         k) (P:A->bool))) /\ ~(u = ring_0 (fraction_ring(adic_completion_ring
         (ring_of_integers k) (P:A->bool))))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    REWRITE_TAC[group_zpow; UNIT_GROUP_POW; UNIT_GROUP] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_POW; DEDEKIND_VALUATION_INV] THEN
    ASM_SIMP_TAC[INT_ARITH `~(&0:int <= n) ==> &0 <= --n`; INT_OF_NUM_OF_INT;
                 INT_MUL_LNEG; INT_NEG_NEG]) in
  let lemma_unit_valuation_one = prove
   (`!(k:A ring) P.
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> ?u. ring_unit (fraction_ring(adic_completion_ring
              (ring_of_integers k) P)) u /\
                  dedekind_valuation
               (adic_completion_ring (ring_of_integers k) P,
                fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                                   a})
               (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
               u = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P w = &1`
    MP_TAC THENL
     [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)`
         ASSUME_TAC THENL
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
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; RING_OF_INTEGERS;
                    IN_ELIM_THM];
      ALL_TAC] THEN
    ALL_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers k))
                (finite_adele_map (ring_of_integers k,k) I (w:A))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit k (w:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      EXISTS_TAC
       `finite_adele_map (ring_of_integers k,k) I (ring_inv k (w:A))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `finite_adele_map (ring_of_integers k,k) I
          (ring_mul k (w:A) (ring_inv k w))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_INV];
        ASM_SIMP_TAC[RING_MUL_RINV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `w:A`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_REWRITE_TAC[finite_adele_valuation] THEN
    MESON_TAC[]) in
  let lemma_group_zpow_cancel = prove
   (`!G (x:A) y n.
          x IN group_carrier G /\ y IN group_carrier G /\
          group_mul G x (group_zpow G y (&1 - n)) = y
          ==> x = group_zpow G y n`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:A. group_mul G z (group_zpow G y (n -
        &1))`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GSYM GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[INT_ARITH `(&1 - n) + (n - &1):int = &0`; GROUP_ZPOW_0] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `group_mul G (y:A) (group_zpow G y (n - &1)) =
      group_mul G (group_zpow G y (&1)) (group_zpow G y (n - &1))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN
    AP_TERM_TAC THEN INT_ARITH_TAC) in
  prove
   (`!(k:A ring)
     (chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P (t:(num->A->bool)#(num->A->bool)->bool).
          number_field k /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                             chi /\
          hecke_unramified_at k chi P /\
          ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                    t
          ==> hecke_local_character k chi P t =
              group_zpow (unit_group complex_ring) (chi(uniformizer_idele k P))
               (dedekind_valuation
                 (adic_completion_ring (ring_of_integers k) P,
                  fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular (adic_completion_ring
                       (ring_of_integers k) P)
                                     a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                 t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k) P)),
        unit_group complex_ring)
       (hecke_local_character k
         (chi:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P)`
    ASSUME_TAC THENL
     [
      SUBGOAL_THEN
       `hecke_local_character k chi P =
        (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) o
        (\c:(num->A->bool)#(num->A->bool)->bool.
           ring_1(infinite_adele_ring k),
           RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
            (\Q. if Q = P then c
                 else ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) Q))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_local_character]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
        REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
         [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
          X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
          REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
          X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
          ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPEC
           `subring_generated
             (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
             (IMAGE
               (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
                 {a | ring_regular (adic_completion_ring (ring_of_integers k) Q)
                        a})
               (ring_carrier (adic_completion_ring (ring_of_integers k)
                               (Q:A->bool))))` RING_UNIT_1) THEN
          REWRITE_TAC[SUBRING_GENERATED]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
        [`c:(num->A->bool)#(num->A->bool)->bool`;
         `d:(num->A->bool)#(num->A->bool)->bool`] THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING] THEN
      REWRITE_TAC[PAIR_EQ; FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
         REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] lemma_unit_valuation_one) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)->complex`; `P:A->bool`; `u:(num->A->bool)#(num->A->bool)->bool`]
      HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool)))` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[field_of_fractions];
      ALL_TAC] THEN
    ABBREV_TAC `m = dedekind_valuation (adic_completion_ring (ring_of_integers
        k) P,fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool))) (ring_fractionate (adic_completion_ring (ring_of_integers
        k) P) {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
        a}) (ideal_generated (adic_completion_ring (ring_of_integers k) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
        (t:(num->A->bool)#(num->A->bool)->bool)` THEN
    MATCH_MP_TAC lemma_group_zpow_cancel THEN
    SUBGOAL_THEN `!z. z IN
        group_carrier(unit_group(fraction_ring(adic_completion_ring
        (ring_of_integers k) (P:A->bool)))) ==> hecke_local_character k
        (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)->complex) P z IN group_carrier(unit_group complex_ring)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
         FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:(num->A->bool)#(num->A->bool)->bool) IN
        group_carrier(unit_group(fraction_ring(adic_completion_ring
        (ring_of_integers k) (P:A->bool)))) /\ u IN
        group_carrier(unit_group(fraction_ring(adic_completion_ring
        (ring_of_integers k) (P:A->bool))))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
        (ring_of_integers k) (P:A->bool))) (group_zpow
        (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool)))) (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m))`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) (P:A->bool)))`;
         `u:(num->A->bool)#(num->A->bool)->bool`; `&1 - m:int`] GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
        (ring_of_integers k) (P:A->bool))) (ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool)))
        (t:(num->A->bool)#(num->A->bool)->bool) (group_zpow
        (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool)))) (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m))) /\
        dedekind_valuation (adic_completion_ring (ring_of_integers k)
        P,fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool)))
        (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
        ring_regular (adic_completion_ring (ring_of_integers k) P) a})
        (ideal_generated (adic_completion_ring (ring_of_integers k) P) (IMAGE
        (adic_completion_ring_map (ring_of_integers k) P) P)) (ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool)))
        (t:(num->A->bool)#(num->A->bool)->bool) (group_zpow
        (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool)))) (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m))) = &1`
        STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) DEDEKIND_VALUATION_MUL o lhand
          o snd) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
          DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
        ASM_SMT_TAC[FIELD_UNIT];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[lemma_valuation_zpow] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (unit_group complex_ring) (hecke_local_character k
         (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex) P t) (group_zpow (unit_group complex_ring)
         (hecke_local_character k
         (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
         ->bool)->complex) P u) (&1 - m)) =
      hecke_local_character k
          (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A
          ->bool)->bool)->complex) P (ring_mul
          (fraction_ring(adic_completion_ring (ring_of_integers k)
          (P:A->bool))) (t:(num->A->bool)#(num->A->bool)->bool) (group_zpow
          (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
          (P:A->bool)))) (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP
         GROUP_HOMOMORPHISM_ZPOW th)]) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`t:(num->A->bool)#(num->A->bool)->bool`;
          `group_zpow (unit_group(fraction_ring(adic_completion_ring
          (ring_of_integers k) (P:A->bool))))
          (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m)`] o last o
          CONJUNCTS o
                  GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool)->complex`; `P:A->bool`; `ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool)))
        (t:(num->A->bool)#(num->A->bool)->bool) (group_zpow
        (unit_group(fraction_ring(adic_completion_ring (ring_of_integers k)
        (P:A->bool)))) (u:(num->A->bool)#(num->A->bool)->bool) (&1 - m))`]
      HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE) THEN
    ASM_REWRITE_TAC[]);;

let EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_PRODUCT =
  let ad193_r0 = prove
     (`!k:A ring. ring_0(ring_of_integers k) = ring_0 k`,
      REWRITE_TAC[RING_OF_INTEGERS]) in
  let ad193_sub = prove
     (`!R (s:B->bool). ring_unit (subring_generated R s) (ring_1 R)`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPEC `subring_generated R (s:B->bool)` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]) in
  let ad193_unit = prove
     (`!(k:A ring) ts (g:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
          FINITE ts /\
          (!Q. Q IN ts /\ prime_ideal (ring_of_integers k) Q /\
               ~(Q = {ring_0 k})
               ==> ring_unit (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q)) (g Q)) /\
          (!Q. ~(Q IN ts) /\ prime_ideal (ring_of_integers k) Q /\
               ~(Q = {ring_0 k})
               ==> g Q = ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q)))
          ==> ring_unit (adele_ring k)
               (ring_1(infinite_adele_ring k),
                RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})} g)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
      REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; ad193_r0;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        ASM_CASES_TAC `(P:A->bool) IN ts` THEN ASM_SIMP_TAC[RING_UNIT_1];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ts:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
        ONCE_REWRITE_TAC[TAUT `p /\ q /\ ~r ==> s <=> p /\ q /\ ~s ==> r`] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; ad193_sub]]) in
  let ad193_fsp = prove
   (`!(k:A ring)
      (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool) S.
          number_field k /\
          group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                             chi /\
          FINITE S /\
          (!P. P IN S
               ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ring_unit (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P)) (f P))
          ==> chi(ring_1(infinite_adele_ring k),
                  RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q IN S then f Q
                        else ring_1(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) Q)))) =
              cproduct S (\P. hecke_local_character k chi P (f P))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                   IN_ELIM_THM; COMPLEX_RING_CLAUSES]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
      SUBGOAL_THEN
       `(ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
          (\Q. ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))) =
        ring_1(adele_ring(k:A ring))`
       SUBST1_TAC THENL
       [REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; ad193_r0];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `S:(A->bool)->bool`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; DISCH_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[hecke_local_character] THEN
    W(fun (asl,w) ->
      let x = rand(lhand(rand w)) and y = rand(rand(rand w)) in
      SUBGOAL_THEN (mk_conj(mk_comb(`ring_unit(adele_ring(k:A ring))`,x),
                            mk_comb(`ring_unit(adele_ring(k:A ring))`,y)))
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC ad193_unit THENL
         [EXISTS_TAC `{P:A->bool}`; EXISTS_TAC `S:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
        ASM_MESON_TAC[IN_INSERT];
        SUBGOAL_THEN (mk_eq(rand(lhs w),
                            list_mk_comb(`ring_mul(adele_ring(k:A ring))`,
                                         [x;y])))
        SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]]]) THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN
    REWRITE_TAC[FINITE_ADELE_RING; ad193_r0; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; IN_INSERT] THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER; IN_INSERT];
      ASM_CASES_TAC `(Q:A->bool) IN S` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_UNIT_IN_CARRIER;
                    IN_INSERT]]) in
  let ad194_cont = prove
   (`!(l:B ring)
      (chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
          number_field l /\ continuous_map (idele_topology l,euclidean) chi
          ==> continuous_map (infinite_idele_topology l,euclidean)
               (\a. chi(a,ring_1(finite_adele_ring(ring_of_integers l))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\a. (chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
            (a,ring_1(finite_adele_ring(ring_of_integers l)))) =
      chi o (\a:(B->complex)->complex.
               (a,ring_1(finite_adele_ring(ring_of_integers(l:B ring)))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
                CONTINUOUS_MAP_ID] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_FINITE_IDELE_TOPOLOGY;
                 IN_ELIM_THM; RING_UNIT_1]) in
  let ad194_fib = prove
   (`!k:A ring l:B ring h.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> (!P. prime_ideal (ring_of_integers l) P /\
                   ~(P = {ring_0(ring_of_integers l)})
                   ==> ?p. prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0(ring_of_integers k)}) /\
                           P IN prime_fibre (k,l) h p) /\
              (!p q P. prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0(ring_of_integers k)}) /\
                       prime_ideal (ring_of_integers k) q /\
                       ~(q = {ring_0(ring_of_integers k)}) /\
                       P IN prime_fibre (k,l) h p /\ P IN prime_fibre (k,l) h q
                       ==> p = q) /\
              (!p P. prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0(ring_of_integers k)}) /\
                     P IN prime_fibre (k,l) h p
                     ==> prime_ideal (ring_of_integers l) P /\
                         ~(P = {ring_0(ring_of_integers l)}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[prime_fibre;
        IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      EXISTS_TAC
       `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
      ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_CONTRACTION];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]) in
  let ad194_split = prove
   (`!(l:B ring)
      (chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
      ts (g:(B->bool)->(num->B->bool)#(num->B->bool)->bool).
          number_field l /\
          group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
                             chi /\
          continuous_map (idele_topology l,euclidean) chi /\
          FINITE ts /\
          (!P. P IN ts
               ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})) /\
          (!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
               ~(P IN ts)
               ==> hecke_unramified_at l chi P) /\
          ring_unit (finite_adele_ring(ring_of_integers l)) g /\
          (!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
               ~(P IN ts)
               ==> ring_unit
                    (subring_generated
                      (fraction_ring(adic_completion_ring
                          (ring_of_integers l) P))
                      (IMAGE (ring_fractionate
                               (adic_completion_ring (ring_of_integers l) P)
                               {a | ring_regular
                                     (adic_completion_ring
                                         (ring_of_integers l) P)
                                     a})
                             (ring_carrier
                               (adic_completion_ring (ring_of_integers l) P))))
                    (g P))
          ==> chi(ring_1(infinite_adele_ring l),g) =
              cproduct ts (\P. hecke_local_character l chi P (g P))`,
    let lemma_sub = prove
     (`!R (s:B->bool). ring_unit (subring_generated R s) (ring_1 R)`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPEC `subring_generated R (s:B->bool)` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]) in
    let lemma_pm = prove
     (`!(l:B ring) x y.
          (ring_1(infinite_adele_ring l),
           ring_mul (finite_adele_ring(ring_of_integers l)) x y) =
          ring_mul (adele_ring l) (ring_1(infinite_adele_ring l),x)
                                  (ring_1(infinite_adele_ring l),y)`,
      REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
      SIMP_TAC[RING_MUL_LID; RING_1]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                   IN_ELIM_THM; COMPLEX_RING_CLAUSES] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_homomorphism" with Failure _ -> false)) THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(ring_of_integers l) = ring_0(l:B ring)`
        ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `EXTENSIONAL {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
                  (g:(B->bool)->(num->B->bool)#(num->B->bool)->bool) /\
      (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
           ==> ring_unit (fraction_ring(adic_completion_ring
                                         (ring_of_integers l) Q)) (g Q))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (finite_adele_ring(ring_of_integers l))
       (g:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
      ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                      IN_ELIM_THM] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `g:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `ts:(B->bool)->bool`] ad193_fsp) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `?gr:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
         ring_unit (finite_adele_ring(ring_of_integers(l:B ring))) gr /\
           (!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
                ==> finite_adele_valuation (ring_of_integers l) P gr = &0) /\
           (!P. P IN ts
                ==> gr P = ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers l) P))) /\
           ring_mul (finite_adele_ring(ring_of_integers l))
            (RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                              ~(Q = {ring_0 l})}
              (\Q. if Q IN ts then g Q
                   else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers l) Q))))
            gr = g`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                         ~(Q = {ring_0 l})}
         (\Q. if Q IN ts
              then ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers l) Q))
              else (g:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q)` THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING;
                        RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_UNIT_1];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
          REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; IN_ELIM_THM] THEN
          X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
          COND_CASES_TAC THENL
           [COND_CASES_TAC THEN ASM_SMT_TAC[lemma_sub];
            POP_ASSUM MP_TAC THEN CONV_TAC TAUT]];
        DISCH_TAC THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
        W(fun (asl,w) -> MP_TAC(ISPECL
          [`ring_of_integers(l:B ring)`; `P:B->bool`; rand(lhs w)]
          FINITE_ADELE_VALUATION_UNIT)) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[lemma_sub] THEN ASM_MESON_TAC[];
        X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
        REWRITE_TAC[FINITE_ADELE_RING] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN
        ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT; IN_ELIM_THM] THEN
        X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
        COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
      (ring_1(infinite_adele_ring l),gr) = Cx(&1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `ts:(B->bool)->bool`] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; SND;
                   FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY; adele_ring;
                   RING_UNIT_PROD_RING; RING_UNIT_1] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring l) (ring_1(infinite_adele_ring(l:B ring)),gr)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]; ALL_TAC] THEN
    W(fun (asl,w) -> SUBGOAL_THEN
      (mk_comb(`ring_unit(adele_ring(l:B ring))`,rand(rhs w))) ASSUME_TAC) THENL
     [MATCH_MP_TAC ad193_unit THEN EXISTS_TAC `ts:(B->bool)->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `g:(B->bool)->(num->B->bool)#(num->B->bool)->bool` &&
      is_comb(lhs(concl th)))) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[lemma_pm] THEN ASM_SIMP_TAC[COMPLEX_MUL_RID]) in
  let ad194_cu = prove
   (`!(fb:A->B->bool) (g:B->complex) S.
          FINITE S /\ (!p. p IN S ==> FINITE(fb p)) /\
          (!p q. p IN S /\ q IN S /\ ~(p = q) ==> DISJOINT (fb p) (fb q))
          ==> cproduct S (\p. cproduct (fb p) g) =
              cproduct (UNIONS (IMAGE fb S)) g`,
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES; IMAGE_CLAUSES; UNIONS_0];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:A`; `S:A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT; IMAGE_CLAUSES; UNIONS_INSERT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `cproduct S (\p. cproduct ((fb:A->B->bool) p) (g:B->complex)) =
      cproduct (UNIONS (IMAGE fb S)) g`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_UNION THEN
    ASM_SIMP_TAC[FINITE_FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT (s:B->bool) (UNIONS t) <=> !u. u IN t ==> DISJOINT s u`;
     FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]) in
  let ad194_b = prove
   (`!k:A ring l:B ring h
      (chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) p
      (u:(B->bool)->(num->B->bool)#(num->B->bool)->bool).
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
                             chi /\
          continuous_map (idele_topology l,euclidean) chi /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          (!P. P IN prime_fibre (k,l) h p ==> hecke_unramified_at l chi P) /\
          u IN semilocal_integral_units (k,l) h p
          ==> semilocal_character (k,l) h chi p u = Cx(&1)`,
    let lemma_sub = prove
     (`!R (s:B->bool). ring_unit (subring_generated R s) (ring_1 R)`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPEC `subring_generated R (s:B->bool)` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]) in
    let lemma_su = prove
     (`!R (s:B->bool) x. ring_unit (subring_generated R s) x ==> ring_unit R x`,
      REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
      MP_TAC(ISPECL [`R:B ring`; `s:B->bool`]
        RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET; SUBRING_GENERATED] THEN MESON_TAC[]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(ring_of_integers l) = ring_0(l:B ring)`
        ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ad194_fib) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      FINITE_PRIME_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(u:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      semilocal_integral_units (k,l) (h:A->B) p` THEN
    REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o GEN `P:B->bool` o
                DISCH `P IN prime_fibre (k,l) (h:A->B) p` o MATCH_MP lemma_su o
                UNDISCH o SPEC `P:B->bool`) THEN
    SUBGOAL_THEN
     `!P. P IN prime_fibre (k,l) (h:A->B) p
          ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0(l:B ring)})`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[semilocal_character] THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `u:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `prime_fibre (k,l) (h:A->B) p`] ad193_fsp) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(fun (asl,w) -> SUBGOAL_THEN
      (mk_comb(`ring_unit(adele_ring(l:B ring))`,rand(lhs w))) MP_TAC) THENL
     [MATCH_MP_TAC ad193_unit THEN EXISTS_TAC `prime_fibre (k,l)
         (h:A->B) p` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
        DISCH_TAC THEN
    W(fun (asl,w) ->
      let gu = rand(rand(lhs w)) in
      SUBGOAL_THEN
       (subst [gu,`gg:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
        `!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0(l:B ring)})
             ==> finite_adele_valuation (ring_of_integers l) P gg = &0`)
       ASSUME_TAC) THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      W(fun (asl,w) -> MP_TAC(ISPECL
        [`ring_of_integers(l:B ring)`; `P:B->bool`; rand(lhs w)]
        FINITE_ADELE_VALUATION_UNIT)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[lemma_sub] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `{P:B->bool | ~hecke_unramified_at l chi P}`] THEN
    ASM_REWRITE_TAC[FST; SND; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; SND;
                 FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY; adele_ring;
                 RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[]) in
  prove
   (`!k:A ring l:B ring h chi.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
                             chi /\
          continuous_map (idele_topology l,euclidean) chi
          ==> continuous_map (infinite_idele_topology l,euclidean)
               (\a. chi(a,ring_1(finite_adele_ring(ring_of_integers l)))) /\
              ?R. FINITE R /\
                  (!p. p IN R ==> prime_ideal (ring_of_integers k) p /\
                                  ~(p = {ring_0(ring_of_integers k)})) /\
                  (!p u. prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN R) /\
                         u IN semilocal_integral_units (k,l) h p
                         ==> semilocal_character (k,l) h chi p u = Cx(&1)) /\
                  (!S t. FINITE S /\ R SUBSET S /\
                         (!p. p IN S ==> prime_ideal (ring_of_integers k) p /\
                                         ~(p = {ring_0(ring_of_integers k)})) /\
                         ring_unit (adele_ring l) t /\
                         (!p. prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN S)
                              ==> semilocal_idele (k,l) h p t IN
                                  semilocal_integral_units (k,l) h p)
                         ==> chi t =
                             chi(FST t,
                                 ring_1(finite_adele_ring(ring_of_integers
                                     l))) *
                             cproduct S
                              (\p. semilocal_character (k,l) h chi p
                                    (semilocal_idele (k,l) h p t)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL [MATCH_MP_TAC ad194_cont THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(ring_of_integers l) = ring_0(l:B ring)`
        ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ad194_fib) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `chi:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
     HECKE_CHARACTER_FINITELY_RAMIFIED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\
           ~(p = {ring_0(ring_of_integers k)}) /\
           ?P. P IN prime_fibre (k,l) (h:A->B) p /\
               ~hecke_unramified_at l
                 (chi:((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
                 P}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `IMAGE (\P. {x | x IN ring_carrier(ring_of_integers k) /\
             (h:A->B) x IN P})
           {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
                ~hecke_unramified_at l
                  (chi:((B->complex)->complex)#
                       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                           ->complex)
                  P}` THEN
        ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN EXISTS_TAC `P:B->bool` THEN
        BETA_TAC THEN
        UNDISCH_TAC `(P:B->bool) IN prime_fibre (k,l) (h:A->B) p` THEN
        REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
          NUMBER_FIELD_PRIMES_ABOVE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ad194_b THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
        MAP_EVERY X_GEN_TAC
         [`S:(A->bool)->bool`; `x:(B->complex)->complex`;
          `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
        STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o
          REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                       IN_ELIM_THM; COMPLEX_RING_CLAUSES] o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                               "group_homomorphism" with Failure _ ->
                                   false)) THEN
        UNDISCH_TAC
         `ring_unit (adele_ring l)
           (x:(B->complex)->complex,
            y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
        REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_unit (adele_ring l)
            (x:(B->complex)->complex,
             ring_1(finite_adele_ring(ring_of_integers l))) /\
          ring_unit (adele_ring l)
            (ring_1(infinite_adele_ring l),
             y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(x:(B->complex)->complex,
           y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) =
          ring_mul (adele_ring l)
           (x,ring_1(finite_adele_ring(ring_of_integers l)))
           (ring_1(infinite_adele_ring l),y)`
        (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
         [REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
          ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
         [`l:B ring`;
          `chi:((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
          `UNIONS (IMAGE (prime_fibre (k,l) (h:A->B)) S)`;
          `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] ad194_split) THEN
        ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                       FINITE_PRIME_FIBRE] THEN
          REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[];
            ASM_SMT_TAC[];
            X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
            SUBGOAL_THEN
             `?p0. prime_ideal (ring_of_integers k) p0 /\
                   ~(p0 = {ring_0(ring_of_integers k)}) /\
                   (P:B->bool) IN prime_fibre (k,l) (h:A->B) p0`
            STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `~((p0:A->bool) IN S)` ASSUME_TAC THENL
             [ASM_SMT_TAC[]; ALL_TAC] THEN
            FIRST_X_ASSUM(MP_TAC o SPEC `p0:A->bool` o check (fun th ->
              can (find_term (fun t -> try fst(dest_const t) =
                "semilocal_integral_units" with Failure _ -> false))
                    (concl th))) THEN
            ASM_REWRITE_TAC[semilocal_idele; semilocal_integral_units;
                IN_ELIM_THM;
                            RESTRICTION; SND] THEN
            DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2) THEN
            ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[semilocal_character; semilocal_idele; SND] THEN
          CONV_TAC SYM_CONV THEN
          TRANS_TAC EQ_TRANS
           `cproduct S (\p. cproduct (prime_fibre (k,l) (h:A->B) p)
               (\P. hecke_local_character l chi P (y P)))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
               DISCH_TAC THEN
            REWRITE_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
                SIMP_TAC[RESTRICTION];
            MATCH_MP_TAC ad194_cu THEN ASM_SIMP_TAC[FINITE_PRIME_FIBRE] THEN
            REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
            ASM_SMT_TAC[]]]]);;

