(* ========================================================================= *)
(* Coinvariant descent at the auxiliary level: IA_TW_COINV_AUX_LEVEL says   *)
(* that the localized corestriction j_deg from tw_units p M Tp to tw_units  *)
(* p M (Tp DIFF V) is onto with kernel spanned by the diamond differences,  *)
(* under the two index hypotheses (the coset counts are units of ro).       *)
(* Route: the Gamma_1-type level, then transfer descent                     *)
(* (COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_DESCENT) through transitivity    *)
(* and the one-coset Mackey formula of j_deg and i_deg.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 41 theorems of this file are kept.  *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Library/pidmodules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/cohenmacaulay.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/representations.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Algebra/hopf.ml";;
needs "Library/dickson.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/powseries.ml";;
needs "Algebra/dvr.ml";;
needs "ANT/integral_primes.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/restrictscalars.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/heckedatamlequiv.ml";;
needs "FLT/twcores.ml";;
needs "FLT/cohtransferexact.ml";;
needs "FLT/localrings.ml";;
needs "FLT/cohcornerrank.ml";;
needs "FLT/heckefull.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "Library/transfer.ml";;
needs "FLT/cohcarrier_calculus.ml";;
needs "FLT/cohcarrier_commute.ml";;
needs "FLT/cohcarrier_index.ml";;

let iatwcoinv1_saved_interface = !the_interface;;
prioritize_real();;

let INTEGER_MOD_UNIT_CRT_SPLIT = prove
 (`!(M:num) (A:num) (B:num) (u:int).
     A * B = M /\ coprime(A,B) /\ ~(M = 0) /\
     u IN group_carrier(unit_group(integer_mod_ring M))
     ==> ?h d. h IN group_carrier(unit_group(integer_mod_ring M)) /\
               d IN group_carrier(unit_group(integer_mod_ring M)) /\
               (h == &1) (mod &A) /\ (h == u) (mod &B) /\
               (d == u) (mod &A) /\ (d == &1) (mod &B) /\
               group_mul (unit_group(integer_mod_ring M)) h d = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < (M:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&A:int,&B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
  UNDISCH_TAC `u IN group_carrier(unit_group(integer_mod_ring M))` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
               INTEGER_MOD_RING] THEN
  UNDISCH_TAC `(A:num) * B = M` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&A:int) * &B = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&A:int`; `&B:int`; `&1:int`; `u:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(ISPECL [`&A:int`; `&B:int`; `u:int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d0:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `h0:int`) THEN
  MAP_EVERY EXISTS_TAC [`h0 rem (&A * &B)`; `d0 rem (&A * &B)`] THEN
  MP_TAC(ISPECL [`h0:int`; `&A * &B:int`] INT_DIVISION) THEN
  MP_TAC(ISPECL [`d0:int`; `&A * &B:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
  SUBGOAL_THEN `!x:int. (x rem (&A * &B) == x) (mod &A) /\
                        (x rem (&A * &B) == x) (mod &B)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_REM_DIV; INTEGER_RULE
     `!x q a b:int. (x - q * a * b == x) (mod a) /\
                    (x - q * a * b == x) (mod b)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h0 rem (&A * &B) == &1) (mod &A) /\
                (h0 rem (&A * &B) == u) (mod &B) /\
                (d0 rem (&A * &B) == u) (mod &A) /\
                (d0 rem (&A * &B) == &1) (mod &B)` MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THEN
    FIRST [EXISTS_TAC `h0:int` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           EXISTS_TAC `d0:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `h = h0 rem (&A * &B)` THEN
  ABBREV_TAC `d = d0 rem (&A * &B)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(u:int,&A) /\ coprime(u,&B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_COPRIME_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(h:int,&A * &B) /\ coprime(d:int,&A * &B)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_COPRIME_RMUL] THEN
    ASM_SMT_TAC[INT_COPRIME_1; INTEGER_RULE
     `!x y n:int. coprime(y,n) /\ (x == y) (mod n) ==> coprime(x,n)`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((h:int) * d == u) (mod (&A * &B))` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a b x y:int. coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
                    ==> (x == y) (mod (a * b))`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[INTEGER_RULE
     `!h d u a:int. (h == &1) (mod a) /\ (d == u) (mod a)
                    ==> (h * d == u) (mod a)`;
                  INTEGER_RULE
     `!h d u a:int. (h == u) (mod a) /\ (d == &1) (mod a)
                    ==> (h * d == u) (mod a)`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_TW_UNITS_DIAMONDS_AT_SPLIT = prove
 (`!(p:num) (M:num) (r:num) (T:num->bool) (V:num->bool).
     ~(M = 0) /\ FINITE V /\ nproduct V I divides M /\
     coprime(nproduct V I,M DIV nproduct V I) /\
     r divides M DIV nproduct V I /\
     (!v. v IN T DIFF V ==> v divides M DIV nproduct V I)
     ==> cohcarrier_tw_diamonds_at M V SUBSET
           cohcarrier_tw_units p M (T DIFF V) INTER
           {u:int | (u == &1) (mod &r)} /\
         cohcarrier_tw_units p M (T DIFF V) INTER
         {u:int | (u == &1) (mod &r)} =
         group_setmul (unit_group(integer_mod_ring M))
          (cohcarrier_tw_units p M T INTER {u:int | (u == &1) (mod &r)})
          (cohcarrier_tw_diamonds_at M V)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; cohcarrier_tw_diamonds_at; group_setmul;
              SUBSET; EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF] THEN
  ABBREV_TAC `A = nproduct (V:num->bool) I` THEN
  ABBREV_TAC `B = M DIV A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:num) * B = M` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:num. v IN V ==> v divides A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP NPRODUCT_DELETE
      (CONJ (ASSUME `FINITE(V:num->bool)`) th))]) THEN
    REWRITE_TAC[I_THM] THEN MESON_TAC[DIVIDES_REFL; DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:int v. v divides M ==> (x rem &M == x) (mod &v)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[num_divides; INT_REM_DIV] THEN
    SIMP_TAC[INTEGER_RULE
     `!x q n m:int. m divides n ==> (x - q * n == x) (mod m)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:num. v divides B ==> v divides M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int n m. (x == y) (mod &n) /\ m divides n ==> (x == y) (mod &m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_divides] THEN MESON_TAC[INTEGER_RULE
     `!x y n m:int. (x == y) (mod n) /\ m divides n ==> (x == y) (mod m)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < (M:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:int` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN STRIP_TAC THEN EXISTS_TAC `1` THEN
      REWRITE_TAC[COPRIME_1; INT_POW_1] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `u:int` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `A:num`; `B:num`; `u:int`]
      INTEGER_MOD_UNIT_CRT_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `d:int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`h:int`; `d:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(v:num) IN V` THENL
       [EXISTS_TAC `1:num` THEN REWRITE_TAC[COPRIME_1; INT_POW_1] THEN
        ASM_MESON_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (is_forall o concl) o
          check (fun th -> can (find_term ((=) `(pow):int->num->int`))
                               (concl th))) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
        X_GEN_TAC `c:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(u:int) pow c` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_CONG_POW THEN
        ASM_MESON_TAC[]];
      ASM_MESON_TAC[INT_CONG_TRANS]];
    DISCH_THEN(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `d:int`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `u IN group_carrier(unit_group(integer_mod_ring M))`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `u = ((h:int) * d) rem &M` SUBST1_TAC THENL
     [ASM_SIMP_TAC[UNIT_GROUP; INTEGER_MOD_RING]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (is_forall o concl) o
          check (fun th -> can (find_term ((=) `h:int`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `c:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(h:int) pow c` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_CONG_POW THEN
      MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(h:int) * d` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!h d n:int. (d == &1) (mod n) ==> (h * d == h) (mod n)`) THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(h:int) * d` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!h d n:int. (h == &1) (mod n) /\ (d == &1) (mod n)
                    ==> (h * d == &1) (mod n)`) THEN
      ASM_MESON_TAC[]]]);;

let COHCARRIER_J_DEG_OP_FAMILY_COMM_ONE = prove
 (`!(r:R ring) (L:num) (H:int->bool) (H':int->bool) (S:num->bool)
    (A:B group#(R->B->B)) (g:num+int) x.
     ~(L = 0) /\ cohcarrier_level_le L L H' H 1 /\
     H subgroup_of unit_group(integer_mod_ring L) /\
     H' subgroup_of unit_group(integer_mod_ring L) /\ module r A /\
     g IN cohcarrier_gens L S /\
     x IN group_carrier(FST(cohcarrier_h1 L H A))
     ==> cohcarrier_j_deg L H' L H 1 A (cohcarrier_op_family L H A g x) =
         cohcarrier_op_family L H' A g (cohcarrier_j_deg L H' L H 1 A x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`; `S:num->bool`;
    `V:B group`; `e:R->B->B`; `g:num+int`; `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(?l. prime l /\ (g:num+int) = INL l) \/
    (?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
         (g:num+int) = INR d)`
  MP_TAC THENL
   [UNDISCH_TAC `(g:num+int) IN cohcarrier_gens L S` THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
                   `(V:B group,e:R->B->B)`]
      COHCARRIER_J_DEG_HECKE_T_COMM_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`L:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cohcarrier_j_deg L H' L H 1 (V:B group,e:R->B->B) x IN
      group_carrier(FST(cohcarrier_h1 L H' (V,e)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `L:num`;
                     `H:int->bool`; `1:num`; `V:B group`; `e:R->B->B`]
        COHCARRIER_J_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `s:int^2^2`;
                   `cohcarrier_j_deg L H' L H 1 (V:B group,e:R->B->B) x`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `s:int^2^2`; `x:int^2^2->B`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `L:num`;
                   `H:int->bool`; `1:num`; `V:B group`; `e:R->B->B`;
                   `s:int^2^2`; `x:int^2^2->B`]
      COHCARRIER_J_DEG_DIAMOND_RAW_COMM) THEN
    ASM_REWRITE_TAC[ARITH_EQ]]);;

let COHCARRIER_DIAMOND_RAW_OP_FAMILY_COMM = prove
 (`!(r:R ring) (M:num) (H:int->bool) (S:num->bool) (A:B group#(R->B->B))
    (s:int^2^2) (g:num+int) x.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     module r A /\ s IN congruence_subgroup_0 M /\
     g IN cohcarrier_gens M S /\
     x IN group_carrier(FST(cohcarrier_h1 M H A))
     ==> cohcarrier_diamond_raw M H s (cohcarrier_op_family M H A g x) =
         cohcarrier_op_family M H A g (cohcarrier_diamond_raw M H s x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`; `V:B group`;
    `e:R->B->B`; `s:int^2^2`; `g:num+int`; `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(?l. prime l /\ (g:num+int) = INL l) \/
    (?d. d IN group_carrier(unit_group(integer_mod_ring M)) /\
         (g:num+int) = INR d)`
  MP_TAC THENL
   [UNDISCH_TAC `(g:num+int) IN cohcarrier_gens M S` THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`;
                   `s:int^2^2`; `V:B group`; `e:R->B->B`; `x:int^2^2->B`]
      COHCARRIER_HECKE_T_DIAMOND_RAW_COMM_PRIME) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cohcarrier_diamond_raw M H s (x:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                     `e:R->B->B`; `s:int^2^2`]
        COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `t:int^2^2`;
                   `cohcarrier_diamond_raw M H s (x:int^2^2->B)`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `t:int^2^2`; `x:int^2^2->B`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `s:int^2^2`;
                   `t:int^2^2`; `V:B group`; `e:R->B->B`; `x:int^2^2->B`]
      COHCARRIER_DIAMOND_RAW_COMM) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_LOCALIZATION_MAP_SCALAR = prove
 (`!r s (M:B group#(A->B->B)) c w.
     ring_multsys r s /\ module r M /\ c IN ring_carrier r /\
     w IN group_carrier(FST(module_localization r s M))
     ==> module_localization_map r s M M (SND M c) w =
         SND(module_localization r s M) (ring_fractionate r s c) w`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`; `c:A`] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
    `module_localization r s (G:B group,e:A->B->B)`;
    `module_localization_map r s (G:B group,e:A->B->B) (G,e) (e c)`;
    `SND(module_localization r s (G:B group,e:A->B->B))
        (ring_fractionate r s c)`]
   MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`; `(e:A->B->B) c`]
      MODULE_LOCALIZATION_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]; SIMP_TAC[]];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; RING_FRACTIONATE_IN_CARRIER];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`; `(e:A->B->B) c`; `x:B`]
      MODULE_LOCALIZATION_MAP_FRACTIONATE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; FST] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
      MODULE_HOMOMORPHISM_FRACTIONATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_SIMP_TAC[]]);;

let COHCARRIER_HECKEDATA_ML_VAR_ACTION = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar g z.
     module r (V,e) /\
     (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
     (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
               ==> op g (op g' x) = op g' (op g x)) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
     g IN gens /\
     z IN group_carrier(FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                              thetabar))
     ==> SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
          (ring_fractionate (poly_ring r gens)
            (ring_carrier(poly_ring r gens) DIFF
             cohcarrier_heckedata_mtheta r gens k alg thetabar)
            (poly_var r g)) z =
         module_localization_map (poly_ring r gens)
          (ring_carrier(poly_ring r gens) DIFF
           cohcarrier_heckedata_mtheta r gens k alg thetabar)
          (cohcarrier_heckedata_module r (V,e) gens op)
          (cohcarrier_heckedata_module r (V,e) gens op) (op g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
    COHCARRIER_HECKEDATA_ML_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `z IN group_carrier(FST(cohcarrier_heckedata_ml r (V:B group,e:A->B->B)
          (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
          (thetabar:G->K)))` THEN
  REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_module] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALIZATION_MAP_SCALAR; POLY_VAR] THEN
  REWRITE_TAC[module_localization_map; FST] THEN
  SIMP_TAC[RESTRICTION]);;

let MODULE_LOCALIZATION_MAP_EQ = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u u'.
     (!x. x IN group_carrier(FST M) ==> u x = u' x)
     ==> module_localization_map r s M N u =
         module_localization_map r s M N u'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_localization_map] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN ASM_SIMP_TAC[]);;

let COHCARRIER_DIAMOND_RAW_SETMUL_REP = prove
 (`!(r:R ring) (M:num) (H:int->bool) (H':int->bool) (D:int->bool)
    (A:B group#(R->B->B)) (s:int^2^2).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M) /\ D SUBSET H' /\
     H' = group_setmul (unit_group(integer_mod_ring M)) H D /\
     module r A /\ s IN cohcarrier_gamma_h M H'
     ==> ?d. d IN D /\
             !x. x IN group_carrier(FST(cohcarrier_h1 M H A))
                 ==> cohcarrier_diamond_raw M H s x =
                     cohcarrier_diamond M H d x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `M:num`; `H:int->bool`; `H':int->bool`; `D:int->bool`;
    `V:B group`; `e:R->B->B`; `s:int^2^2`] THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u:int. u IN H' ==> u IN group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2) IN
    group_setmul (unit_group(integer_mod_ring M)) H D`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; UNIT_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `d:int`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:int) IN group_carrier(unit_group(integer_mod_ring M)) /\
    (d:int) IN group_carrier(unit_group(integer_mod_ring M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `ring_of_int (integer_mod_ring M)
                   ((s:int^2^2)$2$2)`; `s:int^2^2`; `x:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `h:int`; `d:int`; `x:int^2^2->B`]
    COHCARRIER_DIAMOND_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `h:int`;
                 `cohcarrier_diamond M (H:int->bool) d (x:int^2^2->B)`]
    COHCARRIER_DIAMOND_OF_MEM) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `d:int`; `x:int^2^2->B`]
    COHCARRIER_DIAMOND_IN_H1) THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_ML_AT_DIAMOND_VAR_ACTION = prove
 (`!(ro:R ring) (M:num) (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
    thetabar (d:int) (f:(int^2^2->R)->int^2^2->R)
    (z:(int^2^2->R)#((num+int->num)->R)->bool).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (ro,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     d IN group_carrier(unit_group(integer_mod_ring M)) /\
     (!x. x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
          ==> f x = cohcarrier_diamond M H d x) /\
     z IN group_carrier(FST(cohcarrier_ml_at ro M H S k alg thetabar))
     ==> module_localization_map (poly_ring ro (cohcarrier_gens M S))
          (ring_carrier(poly_ring ro (cohcarrier_gens M S)) DIFF
           cohcarrier_heckedata_mtheta ro (cohcarrier_gens M S) k alg
             thetabar)
          (cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H (ring_module ro)),
             SND(cohcarrier_h1 M H (ring_module ro)))
            (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module ro)))
          (cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H (ring_module ro)),
             SND(cohcarrier_h1 M H (ring_module ro)))
            (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module ro)))
          f z =
         SND(cohcarrier_ml_at ro M H S k alg thetabar)
          (cohcarrier_ml_at_frac ro M S k alg thetabar (poly_var ro (INR d)))
          z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(INR d:num+int) IN cohcarrier_gens M S` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`;
    `FST(cohcarrier_h1 M (H:int->bool) (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 M (H:int->bool) (ring_module (ro:R ring)))`;
    `cohcarrier_gens M S`;
    `cohcarrier_op_family M (H:int->bool) (ring_module (ro:R ring))`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `INR d:num+int`;
    `z:(int^2^2->R)#((num+int->num)->R)->bool`]
   COHCARRIER_HECKEDATA_ML_VAR_ACTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_ml_at; PAIR]) THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac; PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `ro:R ring` MODULE_RING_MODULE) THEN
    SPEC_TAC(`ring_module (ro:R ring)`, `A:R group#(R->R->R)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`V:R group`; `e:R->R->R`] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC COHCARRIER_OP_FAMILY_HOMOMORPHISM THEN ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EQ THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY; COHCARRIER_HECKEDATA_MODULE_FST_ALT]);;

let INTEGER_MOD_UNITS_CONG_1_SUBGROUP = prove
 (`!M r. r divides M
         ==> {u:int | u IN group_carrier(unit_group(integer_mod_ring M)) /\
                      (u == &1) (mod &r)}
             subgroup_of unit_group(integer_mod_ring M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:int. (x rem &M == x) (mod &r)` ASSUME_TAC THENL
   [X_GEN_TAC `x:int` THEN UNDISCH_TAC `(r:num) divides (M:num)` THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MP_TAC(SPECL [`x:int`; `&r * &d:int`] INT_DIVISION_SIMP) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_1];
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN ASM_MESON_TAC[];
    X_GEN_TAC `x:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
    MP_TAC(ISPECL [`integer_mod_ring M`; `x:int`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    MP_TAC(SPEC `&1:int` (ASSUME `!x:int. (x rem &M == x) (mod &r)`)) THEN
    MP_TAC(SPEC `x * ring_inv (integer_mod_ring M) x:int`
      (ASSUME `!x:int. (x rem &M == x) (mod &r)`)) THEN
    UNDISCH_TAC `(x:int == &1) (mod &r)` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    MP_TAC(SPEC `x * y:int` (ASSUME `!x:int. (x rem &M == x) (mod &r)`)) THEN
    UNDISCH_TAC `(x:int == &1) (mod &r)` THEN
    UNDISCH_TAC `(y:int == &1) (mod &r)` THEN
    CONV_TAC INTEGER_RULE]);;

let SUBGROUP_INTER_INTEGER_MOD_CONG_1 = prove
 (`!M r (H0:int->bool).
     H0 subgroup_of unit_group(integer_mod_ring M) /\ r divides M
     ==> (H0 INTER {u:int | (u == &1) (mod &r)})
         subgroup_of unit_group(integer_mod_ring M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `H0 INTER {u:int | (u == &1) (mod &r)} =
    H0 INTER {u:int | u IN group_carrier(unit_group(integer_mod_ring M)) /\
                      (u == &1) (mod &r)}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[INTEGER_MOD_UNITS_CONG_1_SUBGROUP]]);;

let COHCARRIER_I_DEG_OP_FAMILY_COMM_ONE = prove
 (`!(r:R ring) (L:num) (H:int->bool) (H':int->bool) (S:num->bool)
    (A:B group#(R->B->B)) (g:num+int) x.
     ~(L = 0) /\ cohcarrier_level_le L L H' H 1 /\
     H subgroup_of unit_group(integer_mod_ring L) /\
     H' subgroup_of unit_group(integer_mod_ring L) /\ module r A /\
     g IN cohcarrier_gens L S /\
     x IN group_carrier(FST(cohcarrier_h1 L H' A))
     ==> cohcarrier_i_deg L H 1 (cohcarrier_op_family L H' A g x) =
         cohcarrier_op_family L H A g (cohcarrier_i_deg L H 1 x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`; `S:num->bool`;
    `V:B group`; `e:R->B->B`; `g:num+int`; `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(?l. prime l /\ (g:num+int) = INL l) \/
    (?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
         (g:num+int) = INR d)`
  MP_TAC THENL
   [UNDISCH_TAC `(g:num+int) IN cohcarrier_gens L S` THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    ASM_CASES_TAC `(l:num) divides L` THENL
     [MP_TAC(ISPECL [`r:R ring`; `L:num`; `L:num`; `H':int->bool`;
                     `H:int->bool`; `1:num`; `l:num`; `V:B group`;
                     `e:R->B->B`; `x:int^2^2->B`]
        COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD);
      MP_TAC(ISPECL [`r:R ring`; `L:num`; `L:num`; `H':int->bool`;
                     `H:int->bool`; `1:num`; `l:num`; `V:B group`;
                     `e:R->B->B`; `x:int^2^2->B`]
        COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME)] THEN
    ASM_REWRITE_TAC[ARITH_EQ; COPRIME_1] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`L:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `cohcarrier_i_deg L H 1 (x:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 L H (V:B group,e:R->B->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `L:num`; `L:num`; `H':int->bool`;
                     `H:int->bool`; `1:num`; `V:B group`; `e:R->B->B`]
        COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `s:int^2^2`;
                   `cohcarrier_i_deg L H 1 (x:int^2^2->B)`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `V:B group`;
                   `e:R->B->B`; `d:int`; `s:int^2^2`; `x:int^2^2->B`]
      COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`L:num`; `L:num`; `H':int->bool`; `H:int->bool`; `1:num`;
                   `s:int^2^2`; `s:int^2^2`; `x:int^2^2->B`]
      COHCARRIER_I_DEG_DIAMOND_RAW_COMM) THEN
    ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; I_THM;
                    INTEGER_RULE `!x:int. &1 divides x`]]);;

let COHCARRIER_J_DEG_ONE_TRANS =
  (* local copy of COHCARRIER_CONJ_UPPER_1 (FLT/cohrungp.ml) *)
  let conj_upper_1 = prove
   (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
    GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]) in
  prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (H'':int->bool)
    (A:B group#(R->B->B)) x.
     ~(L = 0) /\
     H subgroup_of unit_group(integer_mod_ring L) /\
     H' subgroup_of unit_group(integer_mod_ring L) /\
     H'' subgroup_of unit_group(integer_mod_ring L) /\
     cohcarrier_level_le L L H' H 1 /\ cohcarrier_level_le L L H'' H' 1 /\
     module r A /\ x IN group_carrier(FST(cohcarrier_h1 L H A))
     ==> cohcarrier_j_deg L H'' L H' 1 A (cohcarrier_j_deg L H' L H 1 A x) =
         cohcarrier_j_deg L H'' L H 1 A x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `H'':int->bool`; `V:B group`; `e:R->B->B`; `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cohcarrier_level_le L L H'' H 1` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_level_le]) THEN
    REWRITE_TAC[cohcarrier_level_le] THEN ASM_MESON_TAC[INT_REM_REM];
    ALL_TAC] THEN
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [`L:num`; a; `L:num`; b; `1:num`]
      COHCARRIER_J_DEG_COSETS) THEN
    MP_TAC(ISPECL [`L:num`; `L:num`; a; b; `1:num`]
      COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX))
   [`H'':int->bool`,`H:int->bool`; `H'':int->bool`,`H':int->bool`;
    `H':int->bool`,`H:int->bool`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; conj_upper_1;
                  IMAGE_I; I_THM] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`L:num`; `H':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`L:num`; `H'':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET cohcarrier_gamma_h L H' /\
    cohcarrier_gamma_h L H' SUBSET cohcarrier_gamma_h L H'' /\
    cohcarrier_gamma_h L H SUBSET cohcarrier_gamma_h L H''`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h L H),V) (x:int^2^2->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `x IN group_carrier(FST(cohcarrier_h1 L H (V:B group,e:R->B->B)))` THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM; FST]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h L H''` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I;
              FST] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (V:B group)
     {left_coset (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h L H'')) y (cohcarrier_gamma_h L H') |y|
      y IN cohcarrier_gamma_h L H''}
     (\Y. group_sum V
       {left_coset (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h L H')) z (cohcarrier_gamma_h L H) |z|
        z IN cohcarrier_gamma_h L H'}
       (\Z. (x:int^2^2->B) (group_transfer_element
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h L H'))
          (group_transfer_element
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h L H'')) g Y) Z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:num`; `H':int->bool`; `L:num`; `H:int->bool`; `1:num`;
      `(V:B group,e:R->B->B)`; `x:int^2^2->B`;
      `group_transfer_element
         (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h L H'')) g Y`] COHCARRIER_J_DEG_APPLY) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I;
                FST];
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h L H'')`;
      `cohcarrier_gamma_h L H`; `cohcarrier_gamma_h L H'`; `V:B group`;
      `x:int^2^2->B`; `g:int^2^2`] COHCARRIER_TRANSFER_TRANSITIVE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GENERATED_IDEMPOT; group_transfer] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* Top-level copy of the local let mc_transfer_comap of
   FLT/cohjdeghecke.ml: transfer sums along a
   homomorphism f : G' -> G that meets every left coset of k. *)
let GROUP_TRANSFER_COMAP = prove
 (`!(G':J group) (G:K group) (A:B group) f k psi g.
        group_homomorphism(G',G) f /\ k subgroup_of G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        (!x. x IN group_carrier G
             ==> ?y. y IN group_carrier G' /\ f y IN left_coset G x k) /\
        abelian_group A /\ group_homomorphism(subgroup_generated G k,A) psi /\
        g IN group_carrier G'
        ==> group_sum A
              {left_coset G' y {z | z IN group_carrier G' /\ f z IN k} |y|
               y IN group_carrier G'}
              (\X. psi(f(group_transfer_element G' g X))) =
            group_sum A {left_coset G x k |x| x IN group_carrier G}
              (\Y. psi(group_transfer_element G (f g) Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k' = {z | z IN group_carrier G' /\ (f:J->K) z IN k}` THEN
  SUBGOAL_THEN `(k':J->bool) subgroup_of G'` ASSUME_TAC THENL
   [EXPAND_TAC "k'" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism] o
    check (fun th -> concl th = `group_homomorphism(G':J group,G:K group)
        f`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(k:K->bool) SUBSET group_carrier G /\
                (k':J->bool) SUBSET group_carrier G'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G' /\ y IN group_carrier G'
          ==> ((f:J->K) y IN left_coset G (f x) k <=>
               y IN left_coset G' x k')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_LEFT_COSET] THEN
    EXPAND_TAC "k'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV; GROUP_INV;
                  GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `!a x:K. a IN group_carrier G /\ x IN group_carrier G
                ==> (left_coset G a k = left_coset G x k <=>
                     x IN left_coset G a k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEFT_COSET_EQ; IN_LEFT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:J. y IN group_carrier G'
                    ==> y IN left_coset G' y k' /\
                        left_coset G' y k' SUBSET group_carrier G'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:J. y IN group_carrier G'
        ==> (@z. z IN left_coset G' y k') IN left_coset G' y k' /\
            (@z. z IN left_coset G' y k') IN group_carrier G' /\
            left_coset G ((f:J->K)(@z. z IN left_coset G' y k')) k =
            left_coset G (f y) k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:J` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@z:J. z IN left_coset G' y k') IN left_coset G' y k'`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(@z:J. z IN left_coset G' y k') IN group_carrier G'`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `A:B group`; `psi:K->B`;
                 `\Y:K->bool. (f:J->K)(@y. y IN group_carrier G' /\ f y IN
                     Y)`;
                 `(f:J->K) g`] GROUP_TRANSFER_SUM_SECTION) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check
      (is_exists o rand o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `{left_coset G x k |x| x IN group_carrier G} =
    IMAGE (\X:J->bool. left_coset G ((f:J->K)(@z. z IN X)) k)
          {left_coset G' y k' |y| y IN group_carrier G'}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Z:K->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check
        (is_exists o rand o snd o strip_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:J` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `left_coset G' (y:J) k'` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(f:J->K)(@z. z IN left_coset G' y k') IN group_carrier
            G`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `left_coset G (x:K) k =
                      left_coset G ((f:J->K)(@z. z IN left_coset G' y k')) k`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS `left_coset G ((f:J->K) y) k` THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
          ASM_SIMP_TAC[IN_LEFT_COSET_SELF]];
        EXISTS_TAC `y:J` THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN EXISTS_TAC `(f:J->K) y` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a x:J. a IN group_carrier G' /\ x IN group_carrier G'
                ==> (left_coset G' a k' = left_coset G' x k' <=>
                     x IN left_coset G' a k')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEFT_COSET_EQ; IN_LEFT_COSET]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y1:J` THEN DISCH_TAC THEN X_GEN_TAC `y2:J` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `left_coset G ((f:J->K)(@z. z IN left_coset G' y1 k')) k =
      left_coset G (f y1) k /\
      left_coset G ((f:J->K)(@z. z IN left_coset G' y2 k')) k =
      left_coset G (f y2) k` (fun th -> REWRITE_TAC[th])
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC; o_THM] THEN
  X_GEN_TAC `y:J` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `left_coset G ((f:J->K)(@z. z IN left_coset G' y k')) k =
                left_coset G (f y) k` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G ((f:J->K) g) (left_coset G (f y) k) =
                left_coset G (f (group_mul G' g y)) k` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:J. w IN group_carrier G'
          ==> (@u. u IN group_carrier G' /\
                   (f:J->K) u IN left_coset G (f w) k) =
              (@u. u IN left_coset G' w k')`
  (fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_transfer_element] THEN
  ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `(@z:J. z IN left_coset G' (group_mul G' g y) k') IN group_carrier G' /\
    (@z:J. z IN left_coset G' y k') IN group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

let COHCARRIER_I_DEG_J_DEG_ONE_MACKEY =
  (* local copy of COHCARRIER_CONJ_UPPER_1 (FLT/cohrungp.ml) *)
  let conj_upper_1 = prove
   (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
    GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]) in
  prove
 (`!(r:R ring) L (H0:int->bool) (H0':int->bool) (H1:int->bool)
    (H1':int->bool) (A:B group#(R->B->B)) x.
     ~(L = 0) /\
     H0 subgroup_of unit_group(integer_mod_ring L) /\
     H0' subgroup_of unit_group(integer_mod_ring L) /\
     H1 subgroup_of unit_group(integer_mod_ring L) /\
     H1' subgroup_of unit_group(integer_mod_ring L) /\
     cohcarrier_level_le L L H0' H0 1 /\ cohcarrier_level_le L L H0' H1' 1 /\
     cohcarrier_level_le L L H0 H1 1 /\ cohcarrier_level_le L L H1' H1 1 /\
     (!u. u IN H0 /\ u IN H1' ==> u IN H1) /\
     (!u. u IN H0'
          ==> ?h. h IN H0 /\ ring_mul (integer_mod_ring L) u h IN H1') /\
     module r A /\ x IN group_carrier(FST(cohcarrier_h1 L H0 A))
     ==> cohcarrier_i_deg L H1' 1 (cohcarrier_j_deg L H0' L H0 1 A x) =
         cohcarrier_j_deg L H1' L H1 1 A (cohcarrier_i_deg L H1 1 x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:R ring`; `L:num`; `H0:int->bool`; `H0':int->bool`;
    `H1:int->bool`; `H1':int->bool`; `V:B group`; `e:R->B->B`;
    `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [`L:num`; a; `L:num`; b; `1:num`]
      COHCARRIER_J_DEG_COSETS) THEN
    MP_TAC(ISPECL [`L:num`; `L:num`; a; b; `1:num`]
      COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX))
   [`H0':int->bool`,`H0:int->bool`; `H1':int->bool`,`H1:int->bool`;
    `H0':int->bool`,`H1':int->bool`; `H0:int->bool`,`H1:int->bool`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; conj_upper_1;
                  IMAGE_I; I_THM] THEN
  MAP_EVERY (fun a ->
    MP_TAC(ISPECL [`L:num`; a] COHCARRIER_GAMMA_H_SUBGROUP))
   [`H0:int->bool`; `H0':int->bool`; `H1:int->bool`; `H1':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H0 SUBSET cohcarrier_gamma_h L H0' /\
    cohcarrier_gamma_h L H1' SUBSET cohcarrier_gamma_h L H0' /\
    cohcarrier_gamma_h L H1 SUBSET cohcarrier_gamma_h L H1' /\
    cohcarrier_gamma_h L H1 SUBSET cohcarrier_gamma_h L H0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h L H0),V) (x:int^2^2->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `x IN group_carrier(FST(cohcarrier_h1 L H0 (V:B group,e:R->B->B)))` THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H0:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM; FST]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN cohcarrier_gamma_h L H1' /\ z IN cohcarrier_gamma_h L H0} =
    cohcarrier_gamma_h L H1`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
    EQ_TAC THENL
     [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h L H1'),
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h L H0')) (\z:int^2^2. z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y0. y0 IN cohcarrier_gamma_h L H0'
         ==> ?y. y IN cohcarrier_gamma_h L H1' /\
                 y IN left_coset
                   (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h L H0')) y0 (cohcarrier_gamma_h L H0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y0:int^2^2` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[cohcarrier_gamma_h; IN_ELIM_THM]) THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `!u. u IN H0'
          ==> ?h. h IN H0 /\ ring_mul (integer_mod_ring L) u h IN H1'` THEN
    DISCH_THEN(MP_TAC o
      SPEC `ring_of_int (integer_mod_ring L) ((y0:int^2^2)$2$2)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`L:num`; `h:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `group_mul (special_linear_group integer_ring) (y0:int^2^2) s` THEN
    MP_TAC(SPEC `L:num` COHCARRIER_GAMMA0_UNITS) THEN
    SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             CONGRUENCE_SUBGROUP_0; UNIT_GROUP;
             el 3 (CONJUNCTS SUBGROUP_GENERATED)] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `L:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[left_coset; IN_GROUP_SETMUL; IN_SING;
                  el 3 (CONJUNCTS SUBGROUP_GENERATED)] THEN
      MAP_EVERY EXISTS_TAC [`y0:int^2^2`; `s:int^2^2`] THEN
      REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h L H1'` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cohcarrier_i_deg; cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; COHCARRIER_CONJ_LOWER_1;
                  o_THM; I_THM; I_O_ID] THEN
  SUBGOAL_THEN `(g:int^2^2) IN cohcarrier_gamma_h L H0'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h L H1')`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h L H0')`;
    `V:B group`; `\z:int^2^2. z`; `cohcarrier_gamma_h L H0`;
    `x:int^2^2->B`; `g:int^2^2`] GROUP_TRANSFER_COMAP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
  ASM_SMT_TAC[]);;

let COHCARRIER_HECKEDATA_H1_MODULE_HOMOMORPHISM = prove
 (`!(ro:R ring) M (H:int->bool) (H':int->bool) S f.
     ~(M = 0) /\
     H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M) /\
     module_homomorphism ro
      (cohcarrier_h1 M H (ring_module ro),cohcarrier_h1 M H' (ring_module ro))
      f /\
     (!g x. g IN cohcarrier_gens M S /\
            x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
            ==> f (cohcarrier_op_family M H (ring_module ro) g x) =
                cohcarrier_op_family M H' (ring_module ro) g (f x))
     ==> module (poly_ring ro (cohcarrier_gens M S))
          (cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H (ring_module ro)),
             SND(cohcarrier_h1 M H (ring_module ro)))
            (cohcarrier_gens M S)
            (cohcarrier_op_family M H (ring_module ro))) /\
         module (poly_ring ro (cohcarrier_gens M S))
          (cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H' (ring_module ro)),
             SND(cohcarrier_h1 M H' (ring_module ro)))
            (cohcarrier_gens M S)
            (cohcarrier_op_family M H' (ring_module ro))) /\
         module_homomorphism (poly_ring ro (cohcarrier_gens M S))
          (cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H (ring_module ro)),
             SND(cohcarrier_h1 M H (ring_module ro)))
            (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module ro)),
           cohcarrier_heckedata_module ro
            (FST(cohcarrier_h1 M H' (ring_module ro)),
             SND(cohcarrier_h1 M H' (ring_module ro)))
            (cohcarrier_gens M S)
            (cohcarrier_op_family M H' (ring_module ro))) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ro:R ring` MODULE_RING_MODULE) THEN
  REWRITE_TAC[ring_module] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_module]) THEN REWRITE_TAC[ring_module] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`ro:R ring`; `FST(cohcarrier_h1 M (H:int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`;
      `SND(cohcarrier_h1 M (H:int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`]
      MODULE_COHCARRIER_HECKEDATA_MODULE));
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`ro:R ring`; `FST(cohcarrier_h1 M (H':int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`;
      `SND(cohcarrier_h1 M (H':int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`]
      MODULE_COHCARRIER_HECKEDATA_MODULE));
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`ro:R ring`; `FST(cohcarrier_h1 M (H:int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`;
      `SND(cohcarrier_h1 M (H:int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`;
      `FST(cohcarrier_h1 M (H':int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`;
      `SND(cohcarrier_h1 M (H':int->bool)
       (ring_additive_group (ro:R ring),ring_mul ro))`]
      COHCARRIER_HECKEDATA_MODULE_HOMOMORPHISM_INTERTWINE))] THEN
  ASM_SIMP_TAC[MODULE_COHCARRIER_H1] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC COHCARRIER_OP_FAMILY_HOMOMORPHISM THEN
      EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN
  MAP_EVERY EXISTS_TAC [`ro:R ring`; `S:num->bool`] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_LOCALIZATION_MAP_ID = prove
 (`!r s (M:B group#(A->B->B)) w.
     ring_multsys r s /\ module r M /\
     w IN group_carrier(FST(module_localization r s M))
     ==> module_localization_map r s M M (\x. x) w = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module_homomorphism r (M:B group#(A->B->B),M) (\x. x)`
  ASSUME_TAC THENL [REWRITE_TAC[MODULE_HOMOMORPHISM_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_localization_map r s (M:B group#(A->B->B)) M (\x. x)`;
    `\w:B#A->bool. w`] MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_LOCALIZATION_MAP];
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP_FRACTIONATE]];
    DISCH_THEN(MP_TAC o SPEC `w:B#A->bool`) THEN ASM_REWRITE_TAC[]]);;

let COHCARRIER_ML_AT_DIAMOND_VAR_OF_MEM = prove
 (`!(ro:R ring) (M:num) (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
    thetabar (d:int) (z:(int^2^2->R)#((num+int->num)->R)->bool).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (ro,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     d IN H /\
     z IN group_carrier(FST(cohcarrier_ml_at ro M H S k alg thetabar))
     ==> SND(cohcarrier_ml_at ro M H S k alg thetabar)
          (cohcarrier_ml_at_frac ro M S k alg thetabar (poly_var ro (INR d)))
          z = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `d:int`;
    `\x:int^2^2->R. x`; `z:(int^2^2->R)#((num+int->num)->R)->bool`]
    COHCARRIER_ML_AT_DIAMOND_VAR_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      UNDISCH_TAC
       `x IN group_carrier
         (FST(cohcarrier_h1 M H (ring_module (ro:R ring))))` THEN
      REWRITE_TAC[ring_module] THEN DISCH_TAC THEN
      MATCH_MP_TAC COHCARRIER_DIAMOND_OF_MEM THEN
      MAP_EVERY EXISTS_TAC [`ro:R ring`; `ring_additive_group (ro:R ring)`;
                            `ring_mul (ro:R ring)`] THEN
      ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`; `H:int->bool`;
    `S:num->bool`; `\x:int^2^2->R. x`]
    COHCARRIER_HECKEDATA_H1_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_ml_at; cohcarrier_heckedata_ml]) THEN
  MATCH_MP_TAC MODULE_LOCALIZATION_MAP_ID THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
  MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_LEVEL_LE_OF_SUBSET = prove
 (`!L (H:int->bool) (H':int->bool).
     ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\ H SUBSET H'
     ==> cohcarrier_level_le L L H' H 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`] QH_COHCARRIER_LEVEL_LE_REFL) THEN
  ASM_REWRITE_TAC[cohcarrier_level_le] THEN ASM SET_TAC[]);;

let COHCARRIER_J_DEG_ONE_H1_INTERTWINE = prove
 (`!(ro:R ring) M (H:int->bool) (H':int->bool) S.
     ~(M = 0) /\
     H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M) /\
     cohcarrier_level_le M M H' H 1
     ==> module_homomorphism ro
          (cohcarrier_h1 M H (ring_module ro),
           cohcarrier_h1 M H' (ring_module ro))
          (cohcarrier_j_deg M H' M H 1 (ring_module ro)) /\
         (!g x. g IN cohcarrier_gens M S /\
                x IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
                ==> cohcarrier_j_deg M H' M H 1 (ring_module ro)
                     (cohcarrier_op_family M H (ring_module ro) g x) =
                    cohcarrier_op_family M H' (ring_module ro) g
                     (cohcarrier_j_deg M H' M H 1 (ring_module ro) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_module] THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ARITH_EQ; REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_J_DEG_OP_FAMILY_COMM_ONE THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `S:num->bool`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE]]);;

let COHCARRIER_I_DEG_ONE_H1_INTERTWINE = prove
 (`!(ro:R ring) M (H:int->bool) (H':int->bool) S.
     ~(M = 0) /\
     H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M) /\
     cohcarrier_level_le M M H' H 1
     ==> module_homomorphism ro
          (cohcarrier_h1 M H' (ring_module ro),
           cohcarrier_h1 M H (ring_module ro))
          (cohcarrier_i_deg M H 1) /\
         (!g x. g IN cohcarrier_gens M S /\
                x IN group_carrier(FST(cohcarrier_h1 M H' (ring_module ro)))
                ==> cohcarrier_i_deg M H 1
                     (cohcarrier_op_family M H' (ring_module ro) g x) =
                    cohcarrier_op_family M H (ring_module ro) g
                     (cohcarrier_i_deg M H 1 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_module] THEN
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ARITH_EQ; REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_I_DEG_OP_FAMILY_COMM_ONE THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `S:num->bool`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE]]);;

prioritize_real();;
the_interface := iatwcoinv1_saved_interface;;
