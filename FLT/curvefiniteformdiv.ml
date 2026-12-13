(* ========================================================================= *)
(* Divisors on finite constant field forms: for a curve over an algebraic    *)
(* extension of a prime field with constants the base, every divisor is the  *)
(* constant-extension pullback of a divisor of the same degree on a form of  *)
(* the curve over a finite field. The constant-extension pullback is         *)
(* curve_divisor_pullback (k,l,l') h' I.                                     *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/kahler.ml";;
needs "Library/frag.ml";;
needs "Library/isum.ml";;
needs "FLT/curvedivisor.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/curveconstext.ml";;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curvefiniteform.ml";;

let curvefiniteformdiv_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* algebraic extension of prime power fixed                                  *)
(* ------------------------------------------------------------------------- *)

(* If every element of k' is fixed by some power a |-> a^(p^n), n > 0,       *)
(* then k' is algebraic over every subfield (general).                       *)
let ALGEBRAIC_EXTENSION_OF_PRIME_POWER_FIXED = prove
 (`!k k' (i:A->B) p.
        field_extension (k,k') i /\ prime p /\
        (!a. a IN ring_carrier k'
             ==> ?n. 0 < n /\ ring_pow k' a (p EXP n) = a)
        ==> algebraic_extension (k,k') i`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[algebraic_extension] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_POW_FIXED THEN
  EXISTS_TAC `p EXP n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p EXP 1` THEN
  ASM_SIMP_TAC[EXP_1; PRIME_GE_2; LE_EXP] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* Every divisor c of such a curve is the pullback of a divisor d of the     *)
(* same degree on a form over a finite field (the singleton-fibre form of    *)
(* EXISTS_FINITE_CONSTANTFIELD_FORM_FIBERCONSTANTS_EQ_SINGLETON at the       *)
(* support of c; ramification indices 1).                                    *)
let EXISTS_FINITE_CONSTANTFIELD_FORM_PULLBACKCONSTANTS_EQ = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p c.
        field_extension (k',l') h' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k' ==> ?n. 0 < n /\ ring_pow k' a
          (p EXP n) = a) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h'
                (ring_carrier k')),l') I) /\
        curve_over (k',l') h' /\
        curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
        c IN group_carrier(free_abelian_group {w | curve_place (k',l') h' w})
        ==> ?k l d. FINITE (ring_carrier k) /\
                    field_extension (k,k') I /\ field_extension (k,l) h' /\
                    field_extension (l,l') I /\ algebraic_extension (l,l') I /\
                    curve_over (k,l) h' /\
                    finitely_generated_extension (k,l) h' /\
                    subring_generated l'
                     (ring_carrier l UNION IMAGE h' (ring_carrier k')) = l' /\
                    curve_lspace (k,l) h' frag_0 = IMAGE h' (ring_carrier k) /\
                    d IN group_carrier(free_abelian_group
                                        {v | curve_place (k,l) h' v}) /\
                    curve_divisor_pullback (k,l,l') h' I d = c /\
                    curve_divisor_degree (k,l) h' d =
                    curve_divisor_degree (k',l') h' c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `c IN group_carrier(free_abelian_group
                        {w | curve_place (k',l') (h':A->B) w})` THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`;
                 `frag_support(c:(B->bool)frag)`]
    EXISTS_FINITE_CONSTANTFIELD_FORM_FIBERCONSTANTS_EQ_SINGLETON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w w0. w0 IN frag_support c /\ curve_place (k':A ring,l') (h':A->B) w /\
           {y | y IN ring_carrier l /\ y IN w} =
           {y | y IN ring_carrier l /\ y IN w0}
           ==> w = (w0:B->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:(B->bool)->bool. (w:B->bool) IN s` o
      CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension (k:A ring,k') I /\
    separable_extension (k:A ring,k') I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_EXTENSION_OF_PRIME_POWER_FIXED THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
      ASM_SMT_TAC[field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((I:B->B) o (h':A->B)) w <=>
        curve_place (k':A ring,l') (h':A->B) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
    EXISTS_TAC `I:A->A` THEN ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k':A ring,l') (h':A->B) w
        ==> curve_place (k,l) (h':A->B) {y | y IN ring_carrier l /\ y IN w}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h':A->B`;
                   `I:B->B`; `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \v:B->bool. isum {w | w IN frag_support (c:(B->bool)frag) /\
                              {y | y IN ring_carrier (l:B ring) /\ y IN w} = v}
                         (dest_frag c)` THEN
  SUBGOAL_THEN
   `!w. curve_place (k':A ring,l') (h':A->B) w
        ==> (f:(B->bool)->int) {y | y IN ring_carrier l /\ y IN w} =
            dest_frag c w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(w:B->bool) IN frag_support c` THENL
     [SUBGOAL_THEN
       `{w0 | w0 IN frag_support c /\
              {y | y IN ring_carrier l /\ y IN w0} =
              {y | y IN ring_carrier l /\ y IN w}} = {w:B->bool}`
      (fun th -> REWRITE_TAC[th; ISUM_SING]) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w0:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
       [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `{w0 | w0 IN frag_support c /\
              {y | y IN ring_carrier l /\ y IN w0} =
              {y | y IN ring_carrier l /\ y IN w}} = {}:(B->bool)->bool`
      (fun th -> REWRITE_TAC[th; ISUM_CLAUSES]) THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w0:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
        UNDISCH_TAC `~((w:B->bool) IN frag_support c)` THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN INT_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{v | ~((f:(B->bool)->int) v = &0)} =
    IMAGE (\w. {y | y IN ring_carrier l /\ y IN w}) (frag_support c)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[ISUM_CLAUSES]
       `s = {} ==> isum s (g:(B->bool)->int) = &0`) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w0:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(w:B->bool) IN frag_support c` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `dest_frag(mk_frag f) = (f:(B->bool)->int)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support(mk_frag f) =
    IMAGE (\w. {y | y IN ring_carrier l /\ y IN w})
          (frag_support(c:(B->bool)frag))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[frag_support]; ALL_TAC] THEN
  EXISTS_TAC `mk_frag(f:(B->bool)->int)` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[curve_divisor_pullback] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 frag_tybij)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[I_THM] THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
                     `h':A->B`; `h':A->B`; `I:A->A`; `I:B->B`; `w:B->bool`]
        CURVE_CONSTANT_EXTENSION_UNRAMIFIED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM; IMAGE_I]; ALL_TAC] THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[INT_MUL_LID];
      SUBGOAL_THEN `~((w:B->bool) IN frag_support c)` MP_TAC THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[frag_support; IN_ELIM_THM]] THEN
      INT_ARITH_TAC];
    REWRITE_TAC[curve_divisor_degree] THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]]);;

the_interface := curvefiniteformdiv_saved_interface;;
