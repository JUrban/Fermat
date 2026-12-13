(* ========================================================================= *)
(* Modularity lifting, at q: THE CORE OF THE                                 *)
(* HEAD OF THE IHARA-AVOIDANCE ROUTE AT TOP LEVEL. No new mathematics.       *)
(*                                                                           *)
(* FLT/iaavoid.ml proves IHARA_AVOIDANCE_LEVEL_LOWERING in ONE phrase        *)
(* of 190 local bindings. The hypotheses of that theorem are jointly         *)
(* contradictory, so it is of no use; but its local lemmas are sound, and    *)
(* the corrected head (FLT/ml_q_iahead.ml, ML_IA_HEAD) needs them. A         *)
(* local binding cannot be cited from another file: this file holds copies   *)
(* at top level. The comment line before each binding gives the local name   *)
(* and its class (V, K or A: see the parts below).                           *)
(*                                                                           *)
(* NAMES. A theorem is ML_IAC_ followed by the local name in capitals        *)
(* (ra70_ia is ML_IAC_RA70_IA). A local value that is not a theorem (a       *)
(* string, a list of theorems, a tactic, a function) is ml_iac_ followed by  *)
(* the local name (ra105_frac is ml_iac_ra105_frac).                         *)
(*                                                                           *)
(* THE TEXT is that of iaavoid.ml, in its order within each part. What       *)
(* differs: the head of each binding and its final "in"; the names of the    *)
(* local bindings where they are used; two columns less of indentation;      *)
(* lines over 79 columns are broken. Every statement but one is that of      *)
(* iaavoid.ml, letter for letter. Variables keep their names.                *)
(*                                                                           *)
(* THE EXCEPTION is ML_IAC_RA82_STEPD (ra82_stepd). It is stated with        *)
(* ml_ia_steinberg_hyp of FLT/ml_q_defs.ml in the place of                   *)
(* ia_tw_steinberg_hyp, and the determinant clause of its antecedent has the *)
(* diamond hop (INR (&l rem &L)), L the level, where iaavoid.ml has hop (INR *)
(* (&l)): for l >= L the index &l is no generator of the Hecke polynomial    *)
(* ring (see ml_q_defs.ml). Its proof unfolds the new constant and is        *)
(* otherwise that of iaavoid.ml.                                             *)
(*                                                                           *)
(* PART 1. The 143 theorems of the classes V (abstract algebra, no           *)
(* Hecke constant) or K (Hecke side, independent of what is patched) and     *)
(* that use no local binding outside this set: the largest set of V and K    *)
(* theorems that is closed under use.                                        *)
(*                                                                           *)
(* PART 2. The rank at the trivial character and the local values: 31        *)
(* bindings. They are: the 7                                                 *)
(* bindings marked K that use bindings marked A ("to adapt"): the theorems   *)
(* ML_IAC_RA105_PSIQ_INST, ML_IAC_RA105_N6_DIM, ML_IAC_RA106_Z_NZ,           *)
(* ML_IAC_RA99_G4E and 3 tactics; the 4 bindings marked A that these use, in *)
(* unchanged form: ML_IAC_RA104_DIFF_SPAN, ml_iac_ra105_cspan,               *)
(* ML_IAC_RA99_M0_DM, ml_iac_ra105_sM0; and the 20 other local values that   *)
(* are not theorems and lie in ranges marked V or K (strings, tactics,       *)
(* functions; no theorem of part 1 uses one). The head adapts the bindings   *)
(* marked A for a character psi; here they are the forms for the trivial     *)
(* character.                                                                *)
(*                                                                           *)
(* NEEDS. FLT/iaavoid.ml: the constants and the theorems of the tree         *)
(* that the proofs cite. FLT/ml_q_defs.ml: the constant                      *)
(* ml_ia_steinberg_hyp of ML_IAC_RA82_STEPD.                                 *)
(* The file pins the numeral priorities after its needs lines to the order   *)
(* in which a fresh load of iaavoid.ml reads the phrase (complex, real, num, *)
(* int from the top) and restores the interface at its end.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 147 of 151 theorems of this file are kept.    *)

let ml_q_iacore_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/iaavoid.ml";;
needs "FLT/ml_q_defs.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_q_iacore_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;

(* ========================================================================= *)
(* PART 1: the theorems marked V or K, closed under use (143 theorems).      *)
(* ========================================================================= *)

(* ra70_ia: iaavoid.ml, class V. *)

let ML_IAC_RA70_IA = prove
 (`!(O:L ring) mO (R:A ring) mR r n (js:num->((num->num)->L)->bool)
   (hs:num->((num->num)->L)->A) (S:num->X group#(A->X->X)) (bs:num->num->X)
   (D:A) (g:A)
   (hp:((num->num)->L)->A).
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mO /\
        adically_complete O mO /\ FINITE(ring_carrier(quotient_ring O mO)) /\
        local_ring R /\ noetherian_ring R /\ maximal_ideal R mR /\
        adically_complete R mR /\ FINITE(ring_carrier(quotient_ring R mR)) /\
        D IN ring_carrier R /\ g IN ring_carrier R /\
        (!N. ring_ideal (powser_ring O {i:num | i < r}) (js N) /\
             js N SUBSET
             ideal_pow (powser_ring O {i:num | i < r})
               {q | q IN ring_carrier(powser_ring O {i:num | i < r}) /\
                    q monomial_1 IN mO} N) /\
        (!N. ring_homomorphism(powser_ring O {i:num | i < r},R) (hs N)) /\
        (!N q. q IN ring_carrier(powser_ring O {i:num | i < r}) /\
               q monomial_1 IN mO
               ==> hs N q IN mR) /\
        (!N. module R (S N)) /\
        (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
        (!N x. x IN group_carrier(FST(S N))
               ==> ?c. (!i. i < n
                            ==> c i IN ring_carrier
                                  (powser_ring O {i:num | i < r})) /\
                       x = group_sum (FST(S N)) {i:num | i < n}
                             (\i. SND(S N) (hs N (c i)) (bs N i))) /\
        (!N c. (!i. i < n
                    ==> c i IN ring_carrier(powser_ring O {i:num | i < r}))
               ==> (group_sum (FST(S N)) {i:num | i < n}
                      (\i. SND(S N) (hs N (c i)) (bs N i)) =
                    group_id(FST(S N)) <=>
                    !i. i < n ==> c i IN js N)) /\
        (!N x. x IN group_carrier(FST(S N))
               ==> ?y. y IN group_carrier(FST(S N)) /\
                       SND(S N) D x = SND(S N) g y) /\
        integral_domain R /\
        finite_algebra(powser_ring O {i:num | i < r},R) hp /\ ~(n = 0)
        ==> ring_pow R D n IN ideal_generated R {g}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:L ring`; `mO:L->bool`; `R:A ring`; `mR:A->bool`; `r:num`;
                 `n:num`; `js:num->((num->num)->L)->bool`;
                 `hs:num->((num->num)->L)->A`; `S:num->X group#(A->X->X)`;
                 `bs:num->num->X`; `D:A`; `g:A`]
         MODULE_FREE_POWSER_PATCHING_LIMIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f:((num->num)->L)->A`; `G:(num->(num->num)->L) group`;
    `e:A->(num->(num->num)->L)->(num->(num->num)->L)`;
    `b:(num->(num->num)->L)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `CARD(b:(num->(num->num)->L)->bool) = n` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC(ISPECL
   [`O:L ring`; `{i:num | i < r}`; `{i:num | i < r}`; `R:A ring`;
    `hp:((num->num)->L)->A`; `f:((num->num)->L)->A`;
    `G:(num->(num->num)->L) group`;
    `e:A->(num->(num->num)->L)->(num->(num->num)->L)`;
    `b:(num->(num->num)->L)->bool`; `ideal_generated R {g:A}`; `D:A`]
   MODULE_DETERMINANT_TRICK_FREE_POWSER_RING) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; RING_IDEAL_IDEAL_GENERATED] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[CARD_CLAUSES]; ALL_TAC] THEN
  X_GEN_TAC `x:num->(num->num)->L` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->(num->num)->L`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->(num->num)->L`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_INC_GEN; IN_SING;
               NOT_IN_EMPTY]);;

(* ra81_frac_facts: iaavoid.ml, class K. *)

let ML_IAC_RA81_FRAC_FACTS = prove
 (`!(r:R ring) M (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k)
     ==> ring_homomorphism (r,cohcarrier_ml_at_ring r M S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar o poly_const r) /\
         (!d. d IN group_carrier(unit_group(integer_mod_ring M))
              ==> cohcarrier_ml_at_frac r M S k alg thetabar
                   (poly_var r (INR d)) IN
                  ring_carrier(cohcarrier_ml_at_ring r M S k alg thetabar)) /\
         (!c d. c IN ring_carrier r /\
                d IN group_carrier(unit_group(integer_mod_ring M))
                ==> cohcarrier_ml_at_frac r M S k alg thetabar
                     (poly_mul r (poly_const r c) (poly_var r (INR d))) =
                    ring_mul (cohcarrier_ml_at_ring r M S k alg thetabar)
                     (cohcarrier_ml_at_frac r M S k alg thetabar
                       (poly_const r c))
                     (cohcarrier_ml_at_frac r M S k alg thetabar
                       (poly_var r (INR d)))) /\
         cohcarrier_ml_at_frac r M S k alg thetabar
          (poly_const r (ring_1 r)) =
         ring_1 (cohcarrier_ml_at_ring r M S k alg thetabar)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_ml_at_ring; cohcarrier_ml_at_frac] THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:R ring) (cohcarrier_gens M S))
     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) (k:K ring) alg
        thetabar)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring M))
        ==> poly_var (r:R ring) (INR d:num+int) IN
            ring_carrier(poly_ring r (cohcarrier_gens M S))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:R ring) (cohcarrier_gens M S)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                              o_THM]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_mul (r:R ring) (poly_const r c) (poly_var r (INR d:num+int)) =
      ring_mul (poly_ring r (cohcarrier_gens M S)) (poly_const r c)
       (poly_var r (INR d))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_CONST];
    ASM_REWRITE_TAC[]]);;

(* ra82_tw_side: iaavoid.ml, class K. *)

let ML_IAC_RA82_TW_SIDE = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n
    (Q:num->bool) (M:num) (N:num) (Tp:num->bool).
     tw_set qb k rb Sg p n Q /\
     (!l. prime l /\ l divides M * p
          ==> ideal_generated
                (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg) /\
     ~(N = 0) /\ N divides M /\ (!v. v IN Tp ==> prime v /\ v divides N)
     ==> DISJOINT Tp Q /\ ~(cohcarrier_tw_level N Q = 0) /\
         (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set; cohcarrier_tw_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q"))
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!q. q IN Q
        ==> prime q /\
            ~(ideal_generated
               (ring_of_integers (subfield_generated (qb:A ring) {}))
               {ring_of_num qb q} IN (Sg:(A->bool)->bool))`
  ASSUME_TAC THENL [REMOVE_THEN "q" (fun th -> SMT_TAC[th]); ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `v:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime v /\ (v:num) divides M * p` MP_TAC THENL
     [ASM_SMT_TAC[DIVIDES_TRANS; DIVIDES_RMUL]; ASM_SMT_TAC[]];
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[NPRODUCT_EQ_0; I_THM] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    REWRITE_TAC[IN_UNION] THEN X_GEN_TAC `v:num` THEN STRIP_TAC THENL
     [ASM_SMT_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[divides] THEN MESON_TAC[]]);;

(* ra82_frob_exists: iaavoid.ml, class K. *)

let ML_IAC_RA82_FROB_EXISTS = prove
 (`!(k:A ring) p.
        qbar_setting k /\ prime p
        ==> ?v m s. valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p s`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ra82_slice_nonunit: iaavoid.ml, class V. *)

let ML_IAC_RA82_SLICE_NONUNIT = prove
 (`!(r:A ring) v (x:A).
     vring r v /\ ring_unit r (ring_of_num r 2) /\ x IN ring_carrier r /\
     ring_div r (ring_sub r (ring_1 r) x) (ring_of_num r 2) IN vfilt r v 1
     ==> ~ring_unit r (ring_sub r (ring_1 r) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit r (ring_div r (ring_sub r (ring_1 r) x) (ring_of_num r 2):A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 r IN vfilt r (v:A->num) 1` MP_TAC THENL
   [MP_TAC(SPECL [`r:A ring`; `v:A->num`; `1`] RING_IDEAL_VFILT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[IN_RING_IDEAL_RMUL];
    REWRITE_TAC[vfilt; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_1; VRING_1] THEN
    ASM_SMT_TAC[vring; ARITH_RULE `~(1 <= 0)`]]);;

(* ra83_rinf_side: iaavoid.ml, class V. *)

let ML_IAC_RA83_RINF_SIDE = prove
 (`!(r:R ring) nu (ks:X->bool) (xi:X->R) (y:X->num->V) (s:V->bool) rr.
     ia2_ca_hyp r /\ vring r nu /\ FINITE ks /\ FINITE s /\
     (!a b i j. a IN ks /\ b IN ks /\ i IN 1..6 /\ j IN 1..6 /\ y a i = y b j
                ==> a = b /\ i = j) /\
     (!a i. a IN ks /\ i IN 1..6 ==> y a i IN s) /\
     (!a. a IN ks
          ==> xi a IN ring_carrier r /\ ~(xi a = ring_1 r) /\
              ring_div r (ring_sub r (ring_1 r) (xi a)) (ring_of_num r 2) IN
              vfilt r nu 1) /\
     3 * CARD ks +
     CARD {z | z IN s /\ ~(?a i. a IN ks /\ i IN 1..6 /\ z = y a i)} <= rr
     ==> let Rinf = scalar_slices_ring r s ks xi y in
         let mR = {x | x IN ring_carrier Rinf /\ ~ring_unit Rinf x} in
         local_ring Rinf /\ noetherian_ring Rinf /\ maximal_ideal Rinf mR /\
         adically_complete Rinf mR /\
         FINITE(ring_carrier(quotient_ring Rinf mR)) /\
         integral_domain Rinf /\
         ?hp. finite_algebra (powser_ring r {i | i < rr},Rinf) hp`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ia2_ca_hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(scalar_slices_ring (r:R ring) s ks xi
    (y:X->num->V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SCALAR_SLICES_DOMAIN THEN EXISTS_TAC `nu:R->num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ks
        ==> (xi:X->R) a IN ring_carrier r /\
            ~ring_unit r (ring_sub r (ring_1 r) (xi a))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[ML_IAC_RA82_SLICE_NONUNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `s:V->bool`;
    `ideal_generated (powser_ring (r:R ring) (s:V->bool))
       (UNIONS {slice_relations r ((xi:X->R) a) ((y:X->num->V) a) | a IN
         ks})`]
   POWSER_QUOTIENT_COMPLETE_LOCAL) THEN
  REWRITE_TAC[GSYM scalar_slices_ring] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `integral_domain(scalar_slices_ring (r:R ring) s ks xi (y:X->num->V))`
       THEN
    REWRITE_TAC[scalar_slices_ring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING) THEN
    SIMP_TAC[TRIVIAL_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED; PROPER_IDEAL];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SCALAR_SLICES_FINITE THEN
  UNDISCH_THEN
   `!a b i j. a IN ks /\ b IN ks /\ i IN 1..6 /\ j IN 1..6 /\
              (y:X->num->V) a i = y b j
              ==> a = b /\ i = j` (K ALL_TAC) THEN
  ASM_SIMP_TAC[]);;

(* ra83_alpha_exists: iaavoid.ml, class V. *)

let ML_IAC_RA83_ALPHA_EXISTS = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (k:K ring) p n
    (Q:num->bool) (S:num->bool) (thetabar:num+int->K).
     qbar_setting qb /\ ia_theta_frob qb rb k S thetabar /\
     tw_set qb k rb Sg p n Q /\ DISJOINT Q S
     ==> ?al. ia_tw_alpha k thetabar Q al`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ia_tw_alpha; tw_set; ia_theta_frob] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN Q
        ==> ?a:K. a IN ring_carrier k /\
                  ring_add k (ring_pow k a 2)
                   (ring_mul k (ring_of_num k q)
                     ((thetabar:num+int->K) (INR (&q:int)))) =
                  ring_mul k (thetabar (INL q)) a`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]
      THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q IN (S:num->bool))` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] ML_IAC_RA82_FROB_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`])
    THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!r x y:K. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r (ring_pow r x 2) (ring_mul r x y) =
                  ring_mul r (ring_add r x y) x`) THEN
  ASM_REWRITE_TAC[]);;

(* ra95_cs_nonunit: iaavoid.ml, class V. *)

let ML_IAC_RA95_CS_NONUNIT = prove
 (`!(r:R ring) (s:V->bool) (Ri:C ring) (cs:((V->num)->R)->C) (mR:C->bool)
    (q:(V->num)->R).
     local_ring r /\ local_ring Ri /\ maximal_ideal Ri mR /\
     ring_homomorphism(powser_ring r s,Ri) cs /\
     IMAGE cs (ring_carrier(powser_ring r s)) = ring_carrier Ri /\
     q IN ring_carrier(powser_ring r s) /\ ~ring_unit r (q monomial_1)
     ==> cs q IN mR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `mR = {x:C | x IN ring_carrier Ri /\ ~ring_unit Ri x}`
    SUBST1_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ring_carrier(powser_ring (r:R ring) (s:V->bool))
                    ==> (cs:((V->num)->R)->C) p IN ring_carrier Ri`
                      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ring_carrier(powser_ring (r:R ring) (s:V->bool))
                    ==> p monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `s:V->bool`]
     RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_unit] THEN ASM_SIMP_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:C) IN IMAGE (cs:((V->num)->R)->C)
                  (ring_carrier(powser_ring (r:R ring) (s:V->bool)))` MP_TAC
                    THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(V->num)->R` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_unit (powser_ring (r:R ring) (s:V->bool))
      (ring_sub (powser_ring r s) (ring_1 (powser_ring r s))
         (ring_mul (powser_ring r s) q (g:(V->num)->R)))` MP_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL] THEN
    MP_TAC(ISPECL [`r:R ring`; `s:V->bool`]
      RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1] @
      [RING_SUB; RING_MUL; RING_1])) THEN
    SUBGOAL_THEN `(q:(V->num)->R) monomial_1 IN ring_carrier r /\
                  (g:(V->num)->R) monomial_1 IN ring_carrier r`
                    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE
     `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                ==> ring_sub r (ring_1 r) (ring_mul r x y) =
                    ring_add r (ring_1 r) (ring_mul r x (ring_neg r y))`] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_UNIT_MUL_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(V->num)->R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `cs:((V->num)->R)->C`) THEN
  MP_TAC(ASSUME `ring_homomorphism(powser_ring (r:R ring) (s:V->bool),(Ri:C
    ring))
                   (cs:((V->num)->R)->C)`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (C MATCH_MP th)
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1] @
      [RING_SUB; RING_MUL; RING_1])) THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_1] THEN
  MP_TAC(MATCH_MP LOCAL_IMP_NONTRIVIAL_RING (ASSUME `local_ring (Ri:C
    ring)`)) THEN
  REWRITE_TAC[TRIVIAL_RING_10] THEN MESON_TAC[]);;

(* ra95_hs_in_mr: iaavoid.ml, class V. *)

let ML_IAC_RA95_HS_IN_MR = prove
 (`!(r:R ring) (s:V->bool) (Ri:C ring) (cs:((V->num)->R)->C)
    (hs:((num->num)->R)->C) (mO:R->bool) (mR:C->bool) (rr:num).
     local_ring r /\ maximal_ideal r mO /\ local_ring Ri /\ maximal_ideal Ri
       mR /\
     ring_homomorphism(powser_ring r s,Ri) cs /\
     IMAGE cs (ring_carrier(powser_ring r s)) = ring_carrier Ri /\
     (!q. q IN ring_carrier(powser_ring r {i:num | i < rr})
          ==> ?q'. q' IN ring_carrier(powser_ring r s) /\ hs q = cs q' /\
                   q' monomial_1 = q monomial_1)
     ==> !q. q IN ring_carrier(powser_ring r {i:num | i < rr}) /\
             q monomial_1 IN mO
             ==> hs q IN mR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:(num->num)->R` THEN
    STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:(num->num)->R`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q':(V->num)->R` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `s:V->bool`; `Ri:C ring`; `cs:((V->num)->R)->C`;
                 `mR:C->bool`; `q':(V->num)->R`] ML_IAC_RA95_CS_NONUNIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(q:(num->num)->R) monomial_1 IN mO` THEN
  SUBGOAL_THEN `mO = {x:R | x IN ring_carrier r /\ ~ring_unit r x}`
    SUBST1_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ra96_cross_sum: iaavoid.ml, class V. *)

let ML_IAC_RA96_CROSS_SUM = prove
 (`!(G:M group) (E:K->bool) n (f:K->num->M).
     abelian_group G /\ FINITE E /\
     (!b j. b IN E /\ j < n ==> f b j IN group_carrier G)
     ==> group_sum G (E CROSS {j:num | j < n}) (\k. f (FST k) (SND k)) =
         group_sum G {j:num | j < n} (\j. group_sum G E (\b. f b j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:M group`; `{j:num | j < n}`; `\j:num. (E:K->bool)`;
                 `\(j:num) (b:K). (f:K->num->M) b j`]
                   ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(E:K->bool) CROSS {j:num | j < n} =
                IMAGE (\k:num#K. (SND k,FST k)) {j,b | j < n /\ b IN E}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_CROSS; IN_IMAGE; EXISTS_PAIR_THM;
     FORALL_PAIR_THM;
                IN_ELIM_PAIR_THM; PAIR_EQ; IN_ELIM_THM; FST; SND] THEN
                  MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ; FST; SND]
     THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM;
    IN_ELIM_PAIR_THM] THEN
  CONV_TAC(REDEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[o_THM; FST; SND]);;

(* ra97_tb_pre: iaavoid.ml, class V. *)

let ML_IAC_RA97_TB_PRE = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B) (w:num->A)
    (tb:(num->num)->B).
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i)) (ring_1
                S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) = ring_mul S (t x)
              (tb b))
     ==> !b. monomial {i:num | i < rr} b
             ==> ?q. q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
               rr}) /\ h q = tb b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN ring_carrier (powser_ring (r:A ring) {i:num | i <
    rr}) ==> (h:((num->num)->A)->B) z IN ring_carrier S`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
   ALL_TAC] THEN
  MATCH_MP_TAC MONOMIAL_INDUCT THEN CONJ_TAC THENL
  [EXISTS_TAC `ring_1 (powser_ring (r:A ring) {i:num | i < rr})` THEN
    REWRITE_TAC[RING_1; monomial_1] THEN
   ASM_SMT_TAC[RING_HOMOMORPHISM_1];
   ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:num->num`; `x:num`] THEN REWRITE_TAC[IN_ELIM_THM]
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:(num->num)->A` STRIP_ASSUME_TAC)
     ASSUME_TAC)) THEN
  SUBGOAL_THEN `monomial_mul (monomial_var x) (b:num->num) =
                (\i. if i = x then b i + 1 else b i)` SUBST1_TAC THENL
  [REWRITE_TAC[monomial_mul; monomial_var; FUN_EQ_THM] THEN GEN_TAC THEN
   COND_CASES_TAC THEN ARITH_TAC;
   ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  SUBGOAL_THEN `ring_mul S ((h:((num->num)->A)->B) (poly_const r (ring_inv r
    ((w:num->A) x))))
                  (h (poly_const r (w x))) = ring_1 S` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) {i:num | i < rr}`; `S:B
    ring`;
     `poly_const (r:A ring):A->(num->num)->A`; `h:((num->num)->A)->B`]
     RING_HOMOMORPHISM_COMPOSE) THEN
   ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
   DISCH_THEN(fun th -> MP_TAC(SPECL [`ring_inv r ((w:num->A) x)`;
     `(w:num->A) x`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN MP_TAC(MATCH_MP
       RING_HOMOMORPHISM_1 th)) THEN
   ASM_SIMP_TAC[o_THM; RING_INV; RING_MUL_LINV; RING_UNIT_IN_CARRIER];
   ALL_TAC] THEN
  SUBGOAL_THEN `(h:((num->num)->A)->B) (poly_const r (ring_inv r ((w:num->A)
    x))) IN ring_carrier S /\
                h (poly_const r (w x)) IN ring_carrier S`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   ASM_SIMP_TAC[POWSER_CONST; RING_INV; RING_UNIT_IN_CARRIER];
   ALL_TAC] THEN
  SUBGOAL_THEN `poly_const r (ring_inv r ((w:num->A) x)) IN ring_carrier
    (powser_ring (r:A ring) {i:num | i < rr}) /\
                poly_var r x IN ring_carrier (powser_ring (r:A ring) {i:num |
                  i < rr})` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR; IN_ELIM_THM; RING_INV;
    RING_UNIT_IN_CARRIER];
   ALL_TAC] THEN
  EXISTS_TAC `ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (ring_mul
    (powser_ring (r:A ring) {i:num | i < rr}) (poly_const r (ring_inv r
      ((w:num->A) x)))
     (ring_add (powser_ring (r:A ring) {i:num | i < rr}) (ring_1 (powser_ring
       (r:A ring) {i:num | i < rr})) (poly_var r x))) q` THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP
      RING_HOMOMORPHISM_ADD th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_MUL; RING_ADD; RING_1]) THEN
  MATCH_MP_TAC(RING_RULE `!(S:B ring) u v t z.
     u IN ring_carrier S /\ v IN ring_carrier S /\ t IN ring_carrier S /\
     z IN ring_carrier S /\ ring_mul S u v = ring_1 S
     ==> ring_mul S (ring_mul S u (ring_add S (ring_1 S)
           (ring_sub S (ring_mul S v t) (ring_1 S)))) z = ring_mul S t z`)
             THEN
  ASM_REWRITE_TAC[]);;

(* ra97_gen: iaavoid.ml, class V. *)

let ML_IAC_RA97_GEN = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B)
   (tb:(num->num)->B)
    (w:num->A) (E:(num->num)->bool) (G:M group) (e:A->M->M) (act:B->M->M) n
      (v:num->M).
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k)))))
     ==> !x. x IN group_carrier G
             ==> ?c. (!j. j < n ==> c j IN ring_carrier (powser_ring (r:A
               ring) {i:num | i < rr})) /\
                     x = group_sum G {j:num | j < n} (\j. act (h (c j)) (v
                       j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!a y. a IN ring_carrier S /\ y IN group_carrier G
                       ==> (act:B->M->M) a y IN group_carrier G) /\
                (!a y. a IN ring_carrier r /\ y IN group_carrier G
                       ==> (e:A->M->M) a y IN group_carrier G) /\
                (!z. z IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                  rr})
                     ==> (h:((num->num)->A)->B) z IN ring_carrier S)`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL]; ASM_SMT_TAC[MODULE_SMUL];
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
    `t:num->B`;
    `w:num->A`; `tb:(num->num)->B`] ML_IAC_RA97_TB_PRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun tbp ->
    SUBGOAL_THEN `?qb:(num->num)->(num->num)->A. !b. b IN E
                    ==> qb b IN ring_carrier (powser_ring (r:A ring) {i:num |
                      i < rr}) /\
                        (h:((num->num)->A)->B) (qb b) = (tb:(num->num)->B) b`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
     X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN MATCH_MP_TAC tbp THEN
     REWRITE_TAC[monomial] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < rr}` THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT];
      ASM_SIMP_TAC[]];
     ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:M`) THEN ASM_REWRITE_TAC[EXISTS_UNIQUE_THM]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(num->num)#num->A` STRIP_ASSUME_TAC o
    CONJUNCT1) THEN
  EXISTS_TAC `\j:num. ring_sum (powser_ring (r:A ring) {i:num | i < rr}) E
     (\b. ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (poly_const r
       ((cc:(num->num)#num->A) (b,j)))
            ((qb:(num->num)->(num->num)->A) b))` THEN
  REWRITE_TAC[RING_SUM] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:M`
                          then SUBST1_TAC th else failwith "x") THEN
  MP_TAC(BETA_RULE(ISPECL [`G:M group`; `E:(num->num)->bool`; `n:num`;
    `\b j. (e:A->M->M) ((cc:(num->num)#num->A) (b,j))
             ((act:B->M->M) ((tb:(num->num)->B) b) ((v:num->M) j))`]
               ML_IAC_RA96_CROSS_SUM)) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
  [CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
   ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM];
   DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\b. ring_mul (powser_ring (r:A ring) {i:num | i < rr})
    (poly_const r ((cc:(num->num)#num->A) (b,j)))
            ((qb:(num->num)->(num->num)->A) b)`; `E:(num->num)->bool`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S)
        (h:((num->num)->A)->B)`))) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[RING_MUL; POWSER_CONST; IN_CROSS; IN_ELIM_THM]; DISCH_THEN
    SUBST1_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`; `E:(num->num)->bool`;
    `(h:((num->num)->A)->B) o
     (\b. ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (poly_const r
       ((cc:(num->num)#num->A) (b,j)))
            ((qb:(num->num)->(num->num)->A) b))`; `(v:num->M) j`]
              MODULE_RING_SUM_SMUL) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[o_THM; RING_MUL; POWSER_CONST; IN_CROSS; IN_ELIM_THM];
   DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S)
        (h:((num->num)->A)->B)`);
    POWSER_CONST; IN_CROSS; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[POWSER_CONST; IN_CROSS; IN_ELIM_THM]);;

(* ra85_de: iaavoid.ml, class V. *)

let ML_IAC_RA85_DE = prove
 (`!(r:A ring) (E:(V->num)->bool) (C:(V->num)->(V->num)->A) (lam:(V->num)->A)
   J.
        ring_ideal r J /\ FINITE E /\
        (!a b. a IN E /\ b IN E ==> C a b IN ring_carrier r) /\
        (!a b. a IN E /\ b IN E /\ ~(C a b = ring_0 r) ==> monomial_divides b
          a) /\
        (!a. a IN E ==> ring_unit r (C a a)) /\
        (!a. a IN E ==> lam a IN ring_carrier r) /\
        (!b. b IN E ==> ring_sum r E (\a. ring_mul r (lam a) (C a b)) IN J)
        ==> !a. a IN E ==> lam a IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n (b:V->num). b IN E /\
                  CARD {a | a IN E /\ monomial_divides b a} <= n
                  ==> (lam:(V->num)->A) b IN J`
    (fun th -> MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {a | a IN E /\ monomial_divides (b:V->num) a} /\
                  b IN {a | a IN E /\ monomial_divides b a}` MP_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; MONOMIAL_DIVIDES_REFL];
      ASM_MESON_TAC[LE; CARD_EQ_0; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  X_GEN_TAC `b:V->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:V->num. a IN E DELETE b
                  ==> ring_mul r ((lam:(V->num)->A) a) (C a b) IN J`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:V->num` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(C:(V->num)->(V->num)->A) a b = ring_0 r` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; IN_RING_IDEAL_0]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `!x y. x < y /\ y <= SUC n ==> x <= n`) THEN
    EXISTS_TAC `CARD {a | a IN E /\ monomial_divides (b:V->num) a}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[PSUBSET; SUBSET; IN_ELIM_THM; EXTENSION] THEN
    ASM_SMT_TAC[MONOMIAL_DIVIDES_TRANS; MONOMIAL_DIVIDES_ANTISYM;
                  MONOMIAL_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add r (ring_mul r ((lam:(V->num)->A) b) (C b b))
                  (ring_sum r (E DELETE b) (\a. ring_mul r (lam a) (C a b))) =
                ring_sum r E (\a. ring_mul r (lam a) (C a b))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:V->num`;
      `\a. ring_mul r ((lam:(V->num)->A) a) (C a (b:V->num))`;
      `E DELETE (b:V->num)`] (CONJUNCT2 RING_SUM_CLAUSES)) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INSERT_DELETE; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r ((lam:(V->num)->A) b) (C b b) IN ring_carrier r /\
                ring_sum r (E DELETE b) (\a. ring_mul r (lam a) (C a b)) IN
                ring_carrier r /\ (C:(V->num)->(V->num)->A) b b IN
                  ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r ((lam:(V->num)->A) b) (C b b) IN J` ASSUME_TAC
    THENL
   [SUBGOAL_THEN `ring_mul r ((lam:(V->num)->A) b) (C b b) =
        ring_sub r (ring_sum r E (\a. ring_mul r (lam a) (C a b)))
                   (ring_sum r (E DELETE b) (\a. ring_mul r (lam a) (C a b)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC(RING_RULE `x = ring_sub (R:B ring) (ring_add R x y) y`)
        THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam:(V->num)->A) b =
    ring_mul r (ring_mul r (lam b) (C b b)) (ring_inv r (C b b))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_RID];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_INV]]);;

(* ra85_var_pow_mul: iaavoid.ml, class V. *)

let ML_IAC_RA85_VAR_POW_MUL = prove
 (`!(r:A ring) (p:(V->num)->A) (x:V).
        ring_powerseries r p
        ==> !n. poly_mul r (poly_pow r (poly_var r x) n) p =
                \m. if n <= m x
                    then p (\i. if i = x then m i - n else m i)
                    else ring_0 r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[POLY_POW; LE_0; SUB_0; COND_ID; ETA_AX] THEN
    ASM_SIMP_TAC[POLY_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_POW] THEN
  SIMP_TAC[GSYM POLY_MUL_ASSOC; RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
           ASSUME `ring_powerseries r (p:(V->num)->A)`] THEN
  MP_TAC(ISPECL [`r:A ring`;
     `poly_mul r (poly_pow r (poly_var r (x:V)) n) (p:(V->num)->A)`; `x:V`]
     POWSER_VAR_MUL) THEN
  SIMP_TAC[RING_POWERSERIES_MUL; RING_POWERSERIES_POW; RING_POWERSERIES_VAR;
           ASSUME `ring_powerseries r (p:(V->num)->A)`] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[monomial_divides; monomial_div; monomial_var] THEN
  SUBGOAL_THEN `(!i. (if i = x then 1 else 0) <= (m:V->num) i) <=> 1 <= m x`
  SUBST1_TAC THENL
   [EQ_TAC THENL [DISCH_THEN(MP_TAC o SPEC `x:V`) THEN REWRITE_TAC[];
    DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0]];
    ALL_TAC] THEN
  ASM_CASES_TAC `SUC n <= (m:V->num) x` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `1 <= (m:V->num) x /\ n <= m x - 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SUB_0] THEN ASM_ARITH_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ra86_mono_var: iaavoid.ml, class V. *)

let ML_IAC_RA86_MONO_VAR = prove
 (`!(r:A ring) (s:V->bool) (x:V) (m:V->num).
        FINITE(monomial_vars m) /\ monomial_vars m SUBSET s
        ==> (\n. if n = m then ring_1 r else ring_0 r) IN
            ring_carrier(powser_ring r s) /\
            poly_mul r (poly_var r x)
              (\n. if n = m then ring_1 r else ring_0 r) =
            (\n. if n = (\i. if i = x then m i + 1 else m i)
                 then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_powerseries r (\n:V->num. if n = m then ring_1 r else ring_0 (r:A
     ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_powerseries] THEN CONJ_TAC THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1; INFINITE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; poly_vars] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `n:V->num` THEN ASM_CASES_TAC `n:V->num = m` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\n:V->num. if n = m then ring_1 r else ring_0 (r:A ring)`;
                 `x:V`] ML_IAC_RA85_VAR_POW_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
  SUBGOAL_THEN `poly_pow r (poly_var r x) 1 = poly_var (r:A ring) (x:V)`
  SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `1`; POLY_POW] THEN MATCH_MP_TAC POLY_MUL_RID THEN
    REWRITE_TAC[RING_POWERSERIES_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:V->num` THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(1 <= (n:V->num) x /\ (\i:V. if i = x then n i - 1 else n i) = m) <=>
    n = (\i. if i = x then m i + 1 else m i)`
  (fun th -> MP_TAC th) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN X_GEN_TAC `i:V` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:V`) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ARITH_TAC; GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ARITH_TAC]];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_CASES_TAC `1 <= (n:V->num) x` THEN ASM_REWRITE_TAC[]]);;

(* ra86_mono_expand: iaavoid.ml, class V. *)

let ML_IAC_RA86_MONO_EXPAND = prove
 (`!(r:A ring) (s:V->bool) E a.
        FINITE E /\ (!m. m IN E ==> FINITE(monomial_vars m)) /\
        (!m. m IN E ==> monomial_vars m SUBSET s) /\
        a IN ring_carrier(powser_ring r s) /\
        (!m. ~(a m = ring_0 r) ==> m IN E)
        ==> a = ring_sum (powser_ring r s) E
                  (\m. ring_mul (powser_ring r s) (poly_const r (a m))
                         (\n. if n = m then ring_1 r else ring_0 r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. (a:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POWSER_SUM o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[ML_IAC_RA86_MONO_VAR; POWSER_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:V->num` THEN BETA_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `!m:V->num. m IN E
        ==> poly_mul r (poly_const r ((a:(V->num)->A) m))
              (\n. if n = m then ring_1 r else ring_0 r) n =
            if m = n then a n else ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_powerseries r (\n:V->num. if n = m then ring_1 r else ring_0 (r:A
       ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_powerseries] THEN CONJ_TAC THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1; INFINITE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
    ASM_CASES_TAC `m:V->num = n` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r E (\m:V->num. if m = n then (a:(V->num)->A) n else ring_0 r)`
     THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM_DELTA] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[]]);;

(* ra86_mt_step: iaavoid.ml, class V. *)

let ML_IAC_RA86_MT_STEP = prove
 (`!(r:A ring) rr (S:B ring) h t tb w c m x.
        ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
        x < rr /\ ring_unit r w /\ t IN ring_carrier S /\
        h (poly_var r x) =
        ring_sub S (ring_mul S (h (poly_const r w)) t) (ring_1 S) /\
        (!b. tb b IN ring_carrier S) /\
        (!b. tb (\i. if i = x then b i + 1 else b i) = ring_mul S t (tb b)) /\
        monomial_vars m SUBSET {i:num | i < rr} /\
        (!b. c b IN ring_carrier r) /\
        (!b. ~(c b = ring_0 r) ==> monomial_divides b m) /\
        ring_unit r (c m) /\
        h (\n. if n = m then ring_1 r else ring_0 r) =
        ring_sum S {b | monomial_divides b m}
          (\b. ring_mul S (h (poly_const r (c b))) (tb b))
        ==> ?c'. (!b. c' b IN ring_carrier r) /\
                 (!b. ~(c' b = ring_0 r)
                      ==> monomial_divides b
                            (\i. if i = x then m i + 1 else m i)) /\
                 ring_unit r (c' (\i. if i = x then m i + 1 else m i)) /\
                 h (\n. if n = (\i. if i = x then m i + 1 else m i)
                        then ring_1 r else ring_0 r) =
                 ring_sum S
                   {b | monomial_divides b
                          (\i. if i = x then m i + 1 else m i)}
                   (\b. ring_mul S (h (poly_const r (c' b))) (tb b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:num->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < rr}`; `x:num`; `m:num->num`]
    ML_IAC_RA86_MONO_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(r,S)
    (\a:A. (h:((num->num)->A)->B) (poly_const r a))` MP_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `powser_ring (r:A ring) {i:num | i < rr}` THEN
    ASM_REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
    MP_TAC th) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:((num->num)->A)->B)
      (\n. if n = (\i. if i = x then m i + 1 else m i)
           then ring_1 r else ring_0 r) =
    ring_mul S (h (poly_var r x)) (h (\n. if n = m then ring_1 r else ring_0
      r))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    SUBGOAL_THEN
     `poly_mul r (poly_var r x) (\n:num->num. if n = m then ring_1 r else
       ring_0 r) =
      ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (poly_var r x)
        (\n:num->num. if n = m then ring_1 r else ring_0 r)`
    SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `m':num->num = \i. if i = x then m i + 1 else m i` THEN
  ABBREV_TAC `ab = \b:num->num. if 1 <= b x
     then ring_mul r w (c (\i:num. if i = x then b i - 1 else b i))
     else ring_0 (r:A ring)` THEN
  EXISTS_TAC `\b:num->num. ring_sub r ((ab:(num->num)->A) b) (c b)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!b:num->num. (ab:(num->num)->A) b IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "ab" THEN GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_MUL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:num->num. monomial_divides b m ==> monomial_divides b m'`
  ASSUME_TAC THENL
   [EXPAND_TAC "m'" THEN REWRITE_TAC[monomial_divides] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[LE_TRANS; LE_ADD;
      ARITH_RULE `a:num <= b ==> a <= b + 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:num->num. ~((ab:(num->num)->A) b = ring_0 r) ==> monomial_divides b m'`
  ASSUME_TAC THENL
   [EXPAND_TAC "ab" THEN X_GEN_TAC `b:num->num` THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `monomial_divides (\i:num. if i = x then b i - 1 else b i) m`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      DISCH_THEN(fun th -> UNDISCH_TAC `~(ring_mul r w
          (c (\i:num. if i = x then b i - 1 else b i)) = ring_0 (r:A ring))`
            THEN
        REWRITE_TAC[th]) THEN ASM_SIMP_TAC[RING_MUL_RZERO;
          RING_UNIT_IN_CARRIER];
      EXPAND_TAC "m'" THEN REWRITE_TAC[monomial_divides] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    X_GEN_TAC `b:num->num` THEN
    ASM_CASES_TAC `(ab:(num->num)->A) b = ring_0 r` THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(c:(num->num)->A) b = ring_0 r` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
    SUBGOAL_THEN `(c:(num->num)->A) m' = ring_0 r /\
                  (ab:(num->num)->A) m' = ring_mul r w (c m)`
     (fun th -> ASM_SIMP_TAC[th; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL;
                             RING_UNIT_IN_CARRIER]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `monomial_divides (m':num->num) m` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "m'" THEN REWRITE_TAC[monomial_divides] THEN
      DISCH_THEN(MP_TAC o SPEC `x:num`) THEN REWRITE_TAC[] THEN ARITH_TAC;
      EXPAND_TAC "ab" THEN EXPAND_TAC "m'" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `1 <= a + 1`] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_SUB]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE {b | monomial_divides b (m:num->num)} /\
                FINITE {b | monomial_divides b (m':num->num)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MONOMIAL_FINITE_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(x:num) INSERT monomial_vars (m:num->num)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[FINITE_INSERT]; ALL_TAC] THEN
    EXPAND_TAC "m'" THEN
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_INSERT] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:((num->num)->A)->B) (poly_const r w) IN ring_carrier S /\
    (!b. h (poly_const r ((c:(num->num)->A) b)) IN ring_carrier S) /\
    (!b. h (poly_const r ((ab:(num->num)->A) b)) IN ring_carrier S)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sub S
     (ring_sum S {b | monomial_divides b m'}
       (\b. ring_mul S ((h:((num->num)->A)->B) (poly_const r (ab b)))
                       (tb b)))
     (ring_sum S {b | monomial_divides b m'}
       (\b. ring_mul S (h (poly_const r ((c:(num->num)->A) b))) (tb b)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum S {b | monomial_divides b m'}
       (\b. ring_sub S
         (ring_mul S ((h:((num->num)->A)->B) (poly_const r (ab b))) (tb b))
         (ring_mul S (h (poly_const r ((c:(num->num)->A) b))) (tb b)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN
      DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_SUB_RDISTRIB];
      MATCH_MP_TAC RING_SUM_SUB THEN ASM_SIMP_TAC[RING_MUL]]] THEN
  SUBGOAL_THEN
   `ring_sum S {b | monomial_divides b m'}
      (\b. ring_mul S ((h:((num->num)->A)->B) (poly_const r (c b))) (tb b)) =
    ring_sum S {b | monomial_divides b m}
      (\b. ring_mul S (h (poly_const r ((c:(num->num)->A) b))) (tb b))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `b:num->num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(c:(num->num)->A) b = ring_0 r` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum S {b | monomial_divides b m'}
      (\b. ring_mul S ((h:((num->num)->A)->B) (poly_const r (ab b))) (tb b)) =
    ring_mul S (ring_mul S (h (poly_const r w)) t)
     (ring_sum S {b | monomial_divides b m}
       (\b. ring_mul S (h (poly_const r ((c:(num->num)->A) b))) (tb b)))`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL; RING_1; RING_SUM;
                 RING_MUL_LID]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum S
     (IMAGE (\b:num->num i:num. if i = x then b i + 1 else b i)
            {b | monomial_divides b m})
     (\b. ring_mul S ((h:((num->num)->A)->B) (poly_const r (ab b))) (tb b))`
       THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `b:num->num` THEN EXPAND_TAC "m'" THEN
      REWRITE_TAC[monomial_divides] THEN MATCH_MP_TAC MONO_FORALL THEN
      GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `b:num->num` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(ab:(num->num)->A) b = ring_0 r`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_LZERO]) THEN
    EXPAND_TAC "ab" THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(c:(num->num)->A) (\i. if i = x then b i - 1 else b i) = ring_0 r`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO; RING_UNIT_IN_CARRIER]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check
      (fun th -> is_neg(concl th) && is_exists(dest_neg(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    EXISTS_TAC `\i:num. if i = x then b i - 1 else b i` THEN CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum S {b | monomial_divides b m}
     (\b. ring_mul S (ring_mul S ((h:((num->num)->A)->B) (poly_const r w)) t)
            (ring_mul S (h (poly_const r ((c:(num->num)->A) b))) (tb b)))`
              THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ab:(num->num)->A) (\i. if i = x then b i + 1 else b i) =
    ring_mul r w ((c:(num->num)->A) b)`
  SUBST1_TAC THENL
   [EXPAND_TAC "ab" THEN REWRITE_TAC[ARITH_RULE `1 <= a + 1`] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_SUB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (R:B ring) (ring_mul R a c) (ring_mul R b d) =
    ring_mul R (ring_mul R a b) (ring_mul R c d)`) THEN
  ASM_SIMP_TAC[]);;

(* ra86_mt: iaavoid.ml, class V. *)

let ML_IAC_RA86_MT = prove
 (`!(r:A ring) rr (S:B ring) h t tb w m.
        ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
        (!i. i < rr
             ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
                 h (poly_var r i) =
                 ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                   (ring_1 S)) /\
        (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
        (!b x. x < rr
               ==> tb (\i. if i = x then b i + 1 else b i) =
                   ring_mul S (t x) (tb b)) /\
        monomial_vars m SUBSET {i:num | i < rr}
        ==> ?c. (!b. c b IN ring_carrier r) /\
                (!b. ~(c b = ring_0 r) ==> monomial_divides b m) /\
                ring_unit r (c m) /\
                h (\n. if n = m then ring_1 r else ring_0 r) =
                ring_sum S {b | monomial_divides b m}
                  (\b. ring_mul S (h (poly_const r (c b))) (tb b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `PP = \m:num->num. ?c:(num->num)->A.
      (!b. c b IN ring_carrier r) /\
      (!b. ~(c b = ring_0 r) ==> monomial_divides b m) /\
      ring_unit r (c m) /\
      (h:((num->num)->A)->B) (\n. if n = m then ring_1 r else ring_0 r) =
      ring_sum S {b | monomial_divides b m}
        (\b. ring_mul S (h (poly_const r (c b))) ((tb:(num->num)->B) b))` THEN
  SUBGOAL_THEN
   `!m x. x < rr /\ monomial_vars m SUBSET {i:num | i < rr} /\
          (PP:(num->num)->bool) m
          ==> PP (\i. if i = x then m i + 1 else m i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN X_GEN_TAC `m1:num->num` THEN X_GEN_TAC `x:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:(num->num)->A` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
      `h:((num->num)->A)->B`; `(t:num->B) x`; `tb:(num->num)->B`;
      `(w:num->A) x`; `c:(num->num)->A`; `m1:num->num`; `x:num`]
      ML_IAC_RA86_MT_STEP) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `b:num->num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:num->num`; `x:num`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(PP:(num->num)->bool) (\i. 0)` ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN
    EXISTS_TAC `\b:num->num. if b = (\i. 0) then ring_1 r else ring_0 (r:A
      ring)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `{b | monomial_divides b (\i:num. 0)} = {(\i:num. 0)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY;
                  monomial_divides;
                  ARITH_RULE `x <= 0 <=> x = 0`] THEN
      REWRITE_TAC[FUN_EQ_THM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_SING; IN_SING; NOT_IN_EMPTY] THEN
    SUBGOAL_THEN
     `(\n:num->num. if n = (\i. 0) then ring_1 r else ring_0 (r:A ring)) =
      ring_1(powser_ring r {i:num | i < rr}) /\
      poly_const r (ring_1 r) = ring_1(powser_ring r {i:num | i < rr})`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_0; RING_UNIT_1] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_1; RING_0; monomial_divides; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k m. k <= rr /\ monomial_vars m SUBSET {i:num | i < k}
          ==> (PP:(num->num)->bool) m`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`rr:num`; `m:num->num`]) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN EXPAND_TAC "PP" THEN REWRITE_TAC[]] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `m0:num->num` THEN
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; LT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m0:num->num = (\i. 0)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m0:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. (PP:(num->num)->bool) (\i. if i = k then j else m0 i)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        is_imp(snd(strip_forall(concl th))))) THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `monomial_vars m0 SUBSET {i:num | i < SUC k}` THEN
      REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\i. if i = k then SUC j else (m0:num->num) i) =
      (\i. if i = k then (if i = k then j else m0 i) + 1
           else (if i = k then j else m0 i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[ADD1];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      is_imp(snd(strip_forall(concl th))) &&
      is_comb(rand(snd(strip_forall(concl th)))) &&
      not(is_eq(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `monomial_vars m0 SUBSET {i:num | i < SUC k}` THEN
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(m0:num->num) k`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ra86_mt_sum: iaavoid.ml, class V. *)

let ML_IAC_RA86_MT_SUM = prove
 (`!(r:A ring) rr (S:B ring) h t tb w E a.
        ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
        (!i. i < rr
             ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
                 h (poly_var r i) =
                 ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                   (ring_1 S)) /\
        (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
        (!b x. x < rr
               ==> tb (\i. if i = x then b i + 1 else b i) =
                   ring_mul S (t x) (tb b)) /\
        FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
        (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
        a IN ring_carrier(powser_ring r {i:num | i < rr}) /\
        (!m. ~(a m = ring_0 r) ==> m IN E)
        ==> ?C. (!m b. C m b IN ring_carrier r) /\
                (!m b. ~(C m b = ring_0 r) ==> monomial_divides b m) /\
                (!m. m IN E ==> ring_unit r (C m m)) /\
                h a =
                ring_sum S E
                  (\b. ring_mul S
                        (h (poly_const r
                             (ring_sum r E (\m. ring_mul r (a m) (C m b)))))
                        (tb b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:num->num. ?c:(num->num)->A.
      (!b. c b IN ring_carrier r) /\
      (!b. ~(c b = ring_0 r) ==> monomial_divides b m) /\
      (m IN E ==> ring_unit r (c m)) /\
      (m IN E
       ==> (h:((num->num)->A)->B) (\n. if n = m then ring_1 r else ring_0 r) =
           ring_sum S {b | monomial_divides b m}
             (\b. ring_mul S (h (poly_const r (c b))) ((tb:(num->num)->B)
               b)))`
  MP_TAC THENL
   [X_GEN_TAC `m:num->num` THEN ASM_CASES_TAC `(m:num->num) IN E` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
        `h:((num->num)->A)->B`; `t:num->B`; `tb:(num->num)->B`;
        `w:num->A`; `m:num->num`] ML_IAC_RA86_MT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; MESON_TAC[]];
      EXISTS_TAC `\b:num->num. ring_0 (r:A ring)` THEN REWRITE_TAC[RING_0]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
    X_GEN_TAC `C:(num->num)->(num->num)->A` THEN STRIP_TAC] THEN
  EXISTS_TAC `C:(num->num)->(num->num)->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m. (a:(num->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(a:(num->num)->A) IN ring_carrier(powser_ring r {i:num | i < rr})` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m:num->num. m IN E ==> FINITE(monomial_vars m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,S)
    (\x:A. (h:((num->num)->A)->B) (poly_const r x))` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `powser_ring (r:A ring) {i:num | i < rr}` THEN
    ASM_REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] o check (fun th -> rand(concl th) =
      `\x:A. (h:((num->num)->A)->B) (poly_const r x)`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < rr}`; `E:(num->num)->bool`;
                 `a:(num->num)->A`] ML_IAC_RA86_MONO_EXPAND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN
   `!m:num->num. m IN E
      ==> ring_mul (powser_ring r {i:num | i < rr})
            (poly_const r ((a:(num->num)->A) m))
            (\n. if n = m then ring_1 r else ring_0 r) IN
          ring_carrier(powser_ring r {i:num | i < rr}) /\
          (\n:num->num. if n = m then ring_1 r else ring_0 r) IN
          ring_carrier(powser_ring r {i:num | i < rr})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
    ASM_SIMP_TAC[ML_IAC_RA86_MONO_VAR; POWSER_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) o check (fun th ->
      rand(concl th) = `h:((num->num)->A)->B`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum S E (\m. ring_sum S E (\b.
      ring_mul S ((h:((num->num)->A)->B) (poly_const r ((a:(num->num)->A) m)))
        (ring_mul S (h (poly_const r (C m b))) ((tb:(num->num)->B) b))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[POWSER_CONST]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul S ((h:((num->num)->A)->B) (poly_const r ((a:(num->num)->A) m)))
       (ring_sum S E (\b. ring_mul S (h (poly_const r (C (m:num->num) b)))
                           ((tb:(num->num)->B) b)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET
       THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        X_GEN_TAC `b:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `(C:(num->num)->(num->num)->A) m b = ring_0 r`
        SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  FIRST_ASSUM((fun th -> MP_TAC(ISPECL
   [`\m:num->num. ring_mul r ((a:(num->num)->A) m) (C m (b:num->num))`;
    `E:(num->num)->bool`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) o
    check (fun th -> rand(concl th) =
      `\x:A. (h:((num->num)->A)->B) (poly_const r x)`)) THEN
  ASM_SIMP_TAC[RING_MUL; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
  BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[]);;

(* ra87_coords: iaavoid.ml, class V. *)

let ML_IAC_RA87_COORDS = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (II:K->bool) (w:K->B) J (z:K->A).
     module r (G,e) /\ ring_ideal r J /\ FINITE II /\
     (!k. k IN II ==> w k IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL II c /\ (!k. k IN II ==> c k IN ring_carrier
            r) /\
                   x = group_sum G II (\k. e (c k) (w k))) /\
     (!k. k IN II ==> z k IN ring_carrier r) /\
     group_sum G II (\k. e (z k) (w k)) IN
       module_ideal_product r (G,e) J (group_carrier G)
     ==> !k. k IN II ==> z k IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!f:K->A. EXTENSIONAL II (RESTRICTION II f)` ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_1 r:A = ring_0 r` THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:K->A) k = ring_0 r` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ASM_SMT_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k0. k0 IN II
         ==> group_sum G II
              (\k. (e:A->B->B)
                   (RESTRICTION II (\k:K. if k = k0 then ring_1 r else ring_0
                     r) k)
                   ((w:K->B) k)) = w k0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum G II (\k:K. if k = k0 then (w:K->B) k0 else group_id G)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[MODULE_1_SMUL; MODULE_0_SMUL];
      MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k1 k2. k1 IN II /\ k2 IN II /\ (w:K->B) k1 = w k2 ==> k1 =
    k2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:K->B) k1 IN group_carrier G` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`RESTRICTION II (\k:K. if k = k1 then ring_1 r else ring_0 r:A)`;
      `RESTRICTION II (\k:K. if k = k2 then ring_1 r else ring_0 r:A)`]) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[RESTRICTION] THEN MESON_TAC[RING_0; RING_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `k1:K`) THEN ASM_REWRITE_TAC[RESTRICTION]
      THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G SUBSET module_span (r:A ring) (G,e:A->B->B)
    (IMAGE (w:K->B) II)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `x:B IN group_carrier G`)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K->A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `IMAGE (w:K->B) II`]
      SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:B. x IN module_span (r:A ring) (G,e:A->B->B) (IMAGE
      (w:K->B) II)`;
      `G:B group`; `II:K->bool`; `\k:K. (e:A->B->B) (c k) (w k)`]
      GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `J:A->bool`;
    `IMAGE (w:K->B) II`; `group_sum G II (\k. (e:A->B->B) (z k) ((w:K->B)
      k))`]
    MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_IDEAL_PRODUCT_MONO_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `group_sum G II (\k. (e:A->B->B) (z k) ((w:K->B) k))`
   (ASSUME `!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL II c /\ (!k. k IN II ==> c k IN ring_carrier
            r) /\
                   x = group_sum G II (\k. (e:A->B->B) (c k) ((w:K->B) k))`))
                     THEN
  REWRITE_TAC[GROUP_SUM; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`RESTRICTION II (z:K->A)`;
    `RESTRICTION II ((y:B->A) o (w:K->B))`] o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      SIMP_TAC[RESTRICTION; o_THM] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [th]) o
        check (fun th -> is_eq(concl th) &&
          can (find_term ((=) `IMAGE (w:K->B) II`)) (rand(concl th)))) THEN
      MP_TAC(ISPECL [`G:B group`; `w:K->B`; `\b:B. (e:A->B->B) (y b) b`;
        `II:K->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION; o_THM]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    MP_TAC(AP_THM th `k:K`)) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ra87_de_module: iaavoid.ml, class V. *)

let ML_IAC_RA87_DE_MODULE = prove
 (`!(r:A ring) rr (S:B ring) h t tb w E a (G:M group) (e:A->M->M)
    (act:B->M->M) n (v:num->M) J j0.
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     ring_ideal r J /\ j0 < n /\
     a IN ring_carrier(powser_ring r {i:num | i < rr}) /\
     (!m. ~(a m = ring_0 r) ==> m IN E) /\
     act (h a) (v j0) IN module_ideal_product r (G,e) J (group_carrier G)
     ==> !m. a m IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
    `t:num->B`; `tb:(num->num)->B`; `w:num->A`; `E:(num->num)->bool`;
    `a:(num->num)->A`] ML_IAC_RA86_MT_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(num->num)->(num->num)->A`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!m. (a:(num->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:(num->num)->A) IN
      ring_carrier (powser_ring (r:A ring) {i:num | i < rr})` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,S)
    (\x:A. (h:((num->num)->A)->B) (poly_const r x))` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `powser_ring (r:A ring) {i:num | i < rr}` THEN
    ASM_REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] o check (fun th -> rand(concl th) =
      `\x:A. (h:((num->num)->A)->B) (poly_const r x)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k IN (E:(num->num)->bool) CROSS {j:num | j < n}
        ==> (act:B->M->M) (tb (FST k:num->num)) ((v:num->M) (SND k)) IN
            group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[MODULE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN (E:(num->num)->bool) CROSS {j:num | j < n}
        ==> (if SND k = j0
             then ring_sum r E
                   (\m. ring_mul r ((a:(num->num)->A) m)
                         (cc m (FST k:num->num)))
             else ring_0 r) IN ring_carrier r`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_SUM; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G ((E:(num->num)->bool) CROSS {j:num | j < n})
     (\k. (e:A->M->M)
          (if SND k = j0
           then ring_sum r E
                 (\m. ring_mul r ((a:(num->num)->A) m)
                       (cc m (FST k:num->num)))
           else ring_0 r)
          ((act:B->M->M) (tb (FST k)) ((v:num->M) (SND k)))) =
    act (h a) (v j0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) &&
             lhand(concl th) = `(h:((num->num)->A)->B) a`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_RING_SUM_SMUL) o
      rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUM]; DISCH_THEN SUBST1_TAC]
      THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`G:M group`; `(E:(num->num)->bool) CROSS {j:num | j < n}`;
               `IMAGE (\b:num->num. (b,(j0:num))) E`] GROUP_SUM_SUPERSET) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_ELIM_THM; IN_IMAGE; PAIR_EQ; FST; SND] THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
       [ASM_SMT_TAC[]; ASM_SMT_TAC[MODULE_0_SMUL; MODULE_SMUL]];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; FST; SND] THEN
    MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL) THEN
    MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN E
        ==> ring_sum r E
             (\m. ring_mul r ((a:(num->num)->A) m) (cc m b)) IN J`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `(h:((num->num)->A)->B) a`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:M group`; `e:A->M->M`;
      `(E:(num->num)->bool) CROSS {j:num | j < n}`;
      `\k. (act:B->M->M) (tb (FST k:num->num)) ((v:num->M) (SND k))`;
      `J:A->bool`;
      `\k. if SND k = (j0:num)
           then ring_sum r E
                 (\m. ring_mul r ((a:(num->num)->A) m)
                       (cc m (FST k:num->num)))
           else ring_0 r`] ML_IAC_RA87_COORDS) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `(b:num->num,(j0:num))` th)) THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND];
    ALL_TAC] THEN
  X_GEN_TAC `m:num->num` THEN
  ASM_CASES_TAC `(m:num->num) IN E` THENL
   [MP_TAC(ISPECL [`r:A ring`; `E:(num->num)->bool`;
      `cc:(num->num)->(num->num)->A`; `a:(num->num)->A`; `J:A->bool`]
      ML_IAC_RA85_DE) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[IN_RING_IDEAL_0]]);;

(* ra86_df: iaavoid.ml, class V. *)

let ML_IAC_RA86_DF = prove
 (`!(r:A ring) (s:V->bool) (G:A->bool) z.
        FINITE G /\ G SUBSET ring_carrier r /\
        z IN ring_carrier(powser_ring r s) /\
        (!m. z m IN ideal_generated r G)
        ==> z IN ideal_generated (powser_ring r s) (IMAGE (poly_const r) G)`,
  (* FLT/slicedomain.ml *)
  ACCEPT_TAC IDEAL_GENERATED_POWSER_COEFFS);;

(* ra87_jm_stable: iaavoid.ml, class V. *)

let ML_IAC_RA87_JM_STABLE = prove
 (`!(r:A ring) (S:B ring) (G:M group) (e:A->M->M) (act:B->M->M) H J s y.
     module S (G,act) /\ module r (G,e) /\
     (!c. c IN ring_carrier r ==> H c IN ring_carrier S) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (H c) x = e c x) /\
     ring_ideal r J /\ s IN ring_carrier S /\
     y IN module_ideal_product r (G,e) J (group_carrier G)
     ==> act s y IN module_ideal_product r (G,e) J (group_carrier G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  ABBREV_TAC `JM = module_span (r:A ring) (G:M group,e:A->M->M)
    {e a x | a,x | a IN J /\ x IN group_carrier G}` THEN STRIP_TAC THEN
  SUBGOAL_THEN `submodule (r:A ring) (G:M group,e:A->M->M) JM` MP_TAC THENL
   [EXPAND_TAC "JM" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:M group`; `e:A->M->M`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL_ID) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL_INV) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier r /\ x IN group_carrier G
          ==> (act:B->M->M) s ((e:A->M->M) c x) = e c (act s x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(act:B->M->M) (ring_mul S s ((H:A->B) c)) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(act:B->M->M) (ring_mul S ((H:A->B) c) s) x` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `JM SUBSET {y:M | y IN group_carrier G /\ (act:B->M->M) s y IN
    JM}`
  MP_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `JM:M->bool`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM; IN_INTER] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN NO_TAC) THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `JM:M->bool`)) THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ra88_ideal_jm: iaavoid.ml, class V. *)

let ML_IAC_RA88_IDEAL_JM = prove
 (`!(r:A ring) rr (S:B ring) h (G:M group) (e:A->M->M) (act:B->M->M)
    J (G0:A->bool) z.
     module S (G,act) /\ module r (G,e) /\
     ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_ideal r J /\ G0 SUBSET J /\
     z IN ideal_generated (powser_ring r {i:num | i < rr})
            (IMAGE (poly_const r) G0)
     ==> !x. x IN group_carrier G
             ==> act (h z) x IN
                 module_ideal_product r (G,e) J (group_carrier G)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = powser_ring (r:A ring) {i:num | i < rr}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G:M group,e:A->M->M)
      (module_ideal_product r (G,e) J (group_carrier G))`
  MP_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT]; ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier P ==> (h:((num->num)->A)->B) p IN ring_carrier S`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> (poly_const (r:A ring) c:(num->num)->A) IN ring_carrier P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_NEG_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated P (IMAGE (poly_const (r:A ring)) G0) SUBSET
    {p | p IN ring_carrier P /\
         !x. x IN group_carrier G
             ==> (act:B->M->M) ((h:((num->num)->A)->B) p) x IN
                 module_ideal_product r (G,e) J (group_carrier G)}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    REWRITE_TAC[module_ideal_product] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; MODULE_SMUL];
    ALL_TAC] THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:(num->num)->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG] THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(num->num)->A`; `q:(num->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]);
    MAP_EVERY X_GEN_TAC [`p:(num->num)->A`; `q:(num->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    X_GEN_TAC `x:M` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])
      THEN
    MATCH_MP_TAC ML_IAC_RA87_JM_STABLE THEN
    MAP_EVERY EXISTS_TAC
     [`S:B ring`; `\c. (h:((num->num)->A)->B) (poly_const (r:A ring) c)`] THEN
    ASM_SIMP_TAC[]]);;

(* ra97_coef_mip: iaavoid.ml, class V. *)

let ML_IAC_RA97_COEF_MIP = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (G:M group) (e:A->M->M)
    (act:B->M->M) (J:A->bool) (q:(num->num)->A) (x:M).
     module S (G,act) /\ module r (G,e) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     noetherian_ring r /\ ring_ideal r J /\
     q IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ (!m. q m
       IN J) /\ x IN group_carrier G
     ==> act (h q) x IN module_ideal_product r (G,e) J (group_carrier G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?G0:A->bool. FINITE G0 /\ G0 SUBSET J /\ G0 SUBSET
    ring_carrier r /\
                             ideal_generated r G0 = J` STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[GSYM FINITELY_GENERATED_IDEAL_SUBSET] THEN
    ASM_MESON_TAC[noetherian_ring];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
    `G:M group`;
    `e:A->M->M`; `act:B->M->M`; `J:A->bool`; `G0:A->bool`; `q:(num->num)->A`]
    ML_IAC_RA88_IDEAL_JM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [MATCH_MP_TAC ML_IAC_RA86_DF THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

(* ra85_da_split: iaavoid.ml, class V. *)

let ML_IAC_RA85_DA_SPLIT = prove
 (`!(r:A ring) (s:V->bool) (z:(V->num)->A) (x:V) n.
        z IN ring_carrier(powser_ring r s)
        ==> ?a w. a IN ring_carrier(powser_ring r s) /\
                  w IN ring_carrier(powser_ring r s) /\
                  (!m. a m = if m x < n then z m else ring_0 r) /\
                  (!m. w m = z (\i. if i = x then m i + n else m i)) /\
                  z = poly_add r a (poly_mul r (poly_pow r (poly_var r x) n)
                    w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries; poly_vars;
              UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\m:V->num. if m x < n then (z:(V->num)->A) m else ring_0 r` THEN
  EXISTS_TAC `\m:V->num. (z:(V->num)->A) (\i. if i = x then m i + n else m
    i)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m:V->num. monomial_vars m SUBSET
                  monomial_vars (\i. if i = x then m i + n else m i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries r (\m:V->num. (z:(V->num)->A)
                  (\i. if i = x then m i + n else m i))` ASSUME_TAC THENL
   [REWRITE_TAC[ring_powerseries] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INFINITE_SUPERSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[INFINITE_SUPERSET];
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ML_IAC_RA85_VAR_POW_MUL] THEN
  REWRITE_TAC[FUN_EQ_THM; poly_add] THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `(m:V->num) x < n` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ASM_SIMP_TAC[RING_ADD_LZERO]] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ra85_coeff_mul_ideal: iaavoid.ml, class V. *)

let ML_IAC_RA85_COEFF_MUL_IDEAL = prove
 (`!(r:A ring) (f:(V->num)->A) g J K.
        ring_powerseries r f /\ ring_powerseries r g /\
        (!m. f m IN J) /\ (!m. g m IN K)
        ==> !m. poly_mul r f g m IN ideal_prod r J K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PROD; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_powerseries]) THEN ASM_REWRITE_TAC[]);;

(* ra85_da_level: iaavoid.ml, class V. *)

let ML_IAC_RA85_DA_LEVEL = prove
 (`!(r:A ring) rr (d:num->num) (ff:num->(num->num)->A) J II K.
        ring_ideal r J /\ ring_ideal r II /\ ring_ideal (powser_ring (r:A
          ring) {i:num | i < rr}) K /\
        (!i. i < rr
             ==> ff i IN K /\
                 !m. ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ff
                   i) (ring_pow (powser_ring (r:A ring) {i:num | i < rr})
                     (poly_var r i) (d i)) m IN J)
        ==> !t z. t <= rr /\ z IN ring_carrier (powser_ring (r:A ring) {i:num
          | i < rr}) /\ (!m. z m IN II)
                  ==> ?a y z'. a IN ring_carrier (powser_ring (r:A ring)
                    {i:num | i < rr}) /\ (!m. a m IN II) /\
                               (!m. ~(a m = ring_0 r) ==> !i. i < t ==> m i <
                                 d i) /\
                               y IN K /\ z' IN ring_carrier (powser_ring (r:A
                                 ring) {i:num | i < rr}) /\
                               (!m. z' m IN ideal_prod r J II) /\
                               z = ring_add (powser_ring (r:A ring) {i:num |
                                 i < rr}) a (ring_add (powser_ring (r:A ring)
                                   {i:num | i < rr}) y z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `K SUBSET ring_carrier (powser_ring (r:A ring) {i:num | i <
    rr})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`z:(num->num)->A`; `ring_0 (powser_ring (r:A ring)
      {i:num | i < rr})`; `ring_0 (powser_ring (r:A ring) {i:num | i < rr})`]
        THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_0; LT; RING_ADD_RZERO] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID] THEN
    MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_PROD];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:(num->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->A` (X_CHOOSE_THEN `y:(num->num)->A`
    (X_CHOOSE_THEN `z':(num->num)->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < rr}`; `a:(num->num)->A`; `t:num`;
                 `(d:num->num) t`] ML_IAC_RA85_DA_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(num->num)->A` (X_CHOOSE_THEN `w:(num->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_add (powser_ring (r:A ring) {i:num | i < rr}) a1
    (ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
      (powser_ring (r:A ring) {i:num | i < rr}) (poly_var r t) (d t)) w) = a`
  MP_TAC THENL [ASM_REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  UNDISCH_TAC `(a:(num->num)->A) =
    poly_add r a1 (poly_mul r (poly_pow r (poly_var r t) ((d:num->num) t))
      w)` THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:num) < rr` ASSUME_TAC THENL
   [UNDISCH_TAC `SUC t <= rr` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `poly_var r t IN ring_carrier (powser_ring (r:A ring) {i:num |
    i < rr})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(ff:num->(num->num)->A) t IN K /\ ff t IN ring_carrier
    (powser_ring (r:A ring) {i:num | i < rr}) /\
                y IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (w:(num->num)->A) m IN II` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `a1:(num->num)->A` THEN
  EXISTS_TAC `ring_add (powser_ring (r:A ring) {i:num | i < rr}) y (ring_mul
    (powser_ring (r:A ring) {i:num | i < rr}) ((ff:num->(num->num)->A) t) w)`
      THEN
  EXISTS_TAC `ring_sub (powser_ring (r:A ring) {i:num | i < rr}) z' (ring_mul
    (powser_ring (r:A ring) {i:num | i < rr}) (ring_sub (powser_ring (r:A
      ring) {i:num | i < rr}) ((ff:num->(num->num)->A) t)
                (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (poly_var
                  r t) (d t))) w)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0];
    X_GEN_TAC `m:num->num` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LT_SUC_LE; LE_LT] THEN
    STRIP_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num->num` THEN
    SUBGOAL_THEN `ring_sub (powser_ring (r:A ring) {i:num | i < rr}) z'
      (ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (ring_sub
        (powser_ring (r:A ring) {i:num | i < rr}) ((ff:num->(num->num)->A) t)
                (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (poly_var
                  r t) (d t))) w) m =
                  ring_sub r (z' m) (poly_mul r (ring_sub (powser_ring (r:A
                    ring) {i:num | i < rr}) (ff t)
                (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (poly_var
                  r t) (d t))) w m)` SUBST1_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; poly_sub]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]
      ML_IAC_RA85_COEFF_MUL_IDEAL)
      THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_sub (powser_ring (r:A ring) {i:num | i < rr})
      ((ff:num->(num->num)->A) t)
                (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (poly_var
                  r t) (d t)) IN ring_carrier (powser_ring (r:A ring) {i:num
                    | i < rr}) /\
                  w IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                    rr})` MP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    UNDISCH_TAC `z = ring_add (powser_ring (r:A ring) {i:num | i < rr}) a
      (ring_add (powser_ring (r:A ring) {i:num | i < rr}) y z')` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ring_add (powser_ring (r:A ring) {i:num | i < rr}) a1
      (ring_mul (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
        (powser_ring (r:A ring) {i:num | i < rr}) (poly_var r t) (d t)) w) =
          a` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow (powser_ring (r:A ring) {i:num | i < rr})
      (poly_var r t) ((d:num->num) t) IN ring_carrier (powser_ring (r:A ring)
        {i:num | i < rr})`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (R:B ring) (ring_add R a1 (ring_mul R q w)) (ring_add R y z') =
      ring_add R a1 (ring_add R (ring_add R y (ring_mul R f w))
        (ring_sub R z' (ring_mul R (ring_sub R f q) w)))`) THEN
    ASM_REWRITE_TAC[]]);;

(* ra85_da: iaavoid.ml, class V. *)

let ML_IAC_RA85_DA = prove
 (`!(r:A ring) rr (d:num->num) (ff:num->(num->num)->A) J K c k.
        ring_ideal r J /\ ring_ideal (powser_ring (r:A ring) {i:num | i <
          rr}) K /\
        (!i. i < rr
             ==> ff i IN K /\
                 !m. ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ff
                   i) (ring_pow (powser_ring (r:A ring) {i:num | i < rr})
                     (poly_var r i) (d i)) m IN J) /\
        c IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})
        ==> ?a y z. a IN ring_carrier (powser_ring (r:A ring) {i:num | i <
          rr}) /\
                    (!m. ~(a m = ring_0 r) ==> !i. i < rr ==> m i < d i) /\
                    y IN K /\ z IN ring_carrier (powser_ring (r:A ring)
                      {i:num | i < rr}) /\
                    (!m. z m IN ideal_pow r J k) /\
                    c = ring_add (powser_ring (r:A ring) {i:num | i < rr}) a
                      (ring_add (powser_ring (r:A ring) {i:num | i < rr}) y
                        z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `K SUBSET ring_carrier (powser_ring (r:A ring) {i:num | i <
    rr})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `!m:num->num. ring_0 (powser_ring (r:A ring) {i:num | i <
     rr}) m = ring_0 r` ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID]; ALL_TAC]
       THEN
    SUBGOAL_THEN `!m:num->num. (c:(num->num)->A) m IN ring_carrier r`
      ASSUME_TAC THENL
     [UNDISCH_TAC `(c:(num->num)->A) IN ring_carrier (powser_ring (r:A ring)
       {i:num | i < rr})` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 (powser_ring (r:A ring) {i:num | i < rr})`;
      `ring_0 (powser_ring (r:A ring) {i:num | i < rr})`; `c:(num->num)->A`]
        THEN
    ASM_SIMP_TAC[RING_0; IN_RING_IDEAL_0; RING_ADD_LZERO; IDEAL_POW_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:(num->num)->A` (X_CHOOSE_THEN
    `y:(num->num)->A`
    (X_CHOOSE_THEN `z:(num->num)->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `d:num->num`; `ff:num->(num->num)->A`;
                 `J:A->bool`; `ideal_pow r J k:A->bool`;
                   `K:((num->num)->A)->bool`]
    ML_IAC_RA85_DA_LEVEL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(MP_TAC o SPECL [`rr:num`; `z:(num->num)->A`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:(num->num)->A` (X_CHOOSE_THEN
    `y2:(num->num)->A`
    (X_CHOOSE_THEN `z2:(num->num)->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(y:(num->num)->A) IN ring_carrier (powser_ring (r:A ring)
    {i:num | i < rr}) /\ y2 IN ring_carrier (powser_ring (r:A ring) {i:num |
      i < rr})`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_add (powser_ring (r:A ring) {i:num | i < rr}) a a2` THEN
    EXISTS_TAC `ring_add (powser_ring (r:A ring) {i:num | i < rr}) y y2` THEN
  EXISTS_TAC `z2:(num->num)->A` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[POWSER_RING_CLAUSES; poly_add]
      THEN
    ASM_CASES_TAC `(a:(num->num)->A) m = ring_0 r` THEN
    ASM_CASES_TAC `(a2:(num->num)->A) m = ring_0 r` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IDEAL_POW_SUC];
    UNDISCH_TAC `(c:(num->num)->A) = ring_add (powser_ring (r:A ring) {i:num
      | i < rr}) a (ring_add (powser_ring (r:A ring) {i:num | i < rr}) y z)`
        THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(z:(num->num)->A) = ring_add (powser_ring (r:A ring) {i:num
      | i < rr}) a2 (ring_add (powser_ring (r:A ring) {i:num | i < rr}) y2
        z2)` THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (R:B ring) a (ring_add R y (ring_add R a2 (ring_add R y2 z2)))
       =
      ring_add R (ring_add R a a2) (ring_add R (ring_add R y y2) z2)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ra95_ff_zero: iaavoid.ml, class V. *)

let ML_IAC_RA95_FF_ZERO = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B) (w:num->A)
    (G:M group) (act:B->M->M) (d:num->num) (i:num) (x:M).
     module S (G,act) /\
     ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i)) (ring_1
                S)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (d i)) x = x) /\
     i < rr /\ x IN group_carrier G
     ==> act (h (ring_sub (powser_ring r {i:num | i < rr})
                 (ring_pow (powser_ring r {i:num | i < rr})
                   (ring_add (powser_ring r {i:num | i < rr})
                     (ring_1 (powser_ring r {i:num | i < rr})) (poly_var r
                       i)) (d i))
                 (poly_const r (ring_pow r (w i) (d i))))) x = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(i:num) < rr`)) THEN
  SUBGOAL_THEN `(w:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN ring_carrier(powser_ring (r:A ring) {i:num | i < rr})
                    ==> (h:((num->num)->A)->B) q IN ring_carrier S`
                      ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,S) ((h:((num->num)->A)->B) o poly_const
    r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (r:A ring) {i:num | i < rr}` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST]; ALL_TAC] THEN
  MP_TAC(ASSUME `ring_homomorphism(powser_ring (r:A ring) {i:num | i <
    rr},(S:B ring))
                   (h:((num->num)->A)->B)`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (C MATCH_MP th)
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
       RING_HOMOMORPHISM_1] @
      [RING_SUB; RING_POW; RING_ADD; RING_1; POWSER_VAR; POWSER_CONST;
        IN_ELIM_THM])) THEN
  SUBGOAL_THEN `(h:((num->num)->A)->B) (poly_const r ((w:num->A) i)) IN
    ring_carrier S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POWSER_CONST]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE `!(S:B ring) a. a IN ring_carrier S
      ==> ring_add S (ring_1 S) (ring_sub S a (ring_1 S)) = a`; RING_MUL] THEN
  SUBGOAL_THEN `(h:((num->num)->A)->B) (poly_const r (ring_pow r (w i) (d
    i))) =
                ring_pow S (h (poly_const r ((w:num->A) i))) ((d:num->num) i)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `S:B ring`; `(h:((num->num)->A)->B) o
     poly_const r`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
    MATCH_MP MODULE_MUL_SMUL th; RING_MUL; RING_POW]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; RING_POW;
    GROUP_DIV_REFL]));;

(* ra95_pe_root: iaavoid.ml, class V. *)

let ML_IAC_RA95_PE_ROOT = prove
 (`!(r:A ring) (mO:A->bool) (p:num) (n:num) (c:A).
     maximal_ideal r mO /\ prime p /\ ring_of_num r p IN mO /\ c IN
       ring_carrier r /\
     ring_sub r (ring_pow r c (p EXP n)) (ring_1 r) IN mO
     ==> ring_sub r c (ring_1 r) IN mO`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (r:A ring) mO` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `mO:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(quotient_ring (r:A ring) mO)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r
                      ==> (x IN mO <=>
                           ring_coset r mO x = ring_0(quotient_ring r mO))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[SYM(MATCH_MP RING_HOMOMORPHISM_0 th)])
      THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_0; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset r mO (c:A) IN ring_carrier(quotient_ring r mO)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  UNDISCH_TAC `ring_sub r (ring_pow r (c:A) (p EXP n)) (ring_1 r) IN mO` THEN
  UNDISCH_TAC `ring_of_num (r:A ring) p IN mO` THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_OF_NUM] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC(map (C MATCH_MP th)
    [RING_HOMOMORPHISM_RING_OF_NUM]) THEN
    ASM_SIMP_TAC(map (C MATCH_MP th)
    [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1] @
    [RING_POW; RING_1])) THEN
  MP_TAC(ASSUME `field(quotient_ring (r:A ring) mO)`) THEN
  MP_TAC(ASSUME `ring_coset r mO (c:A) IN ring_carrier(quotient_ring r mO)`)
    THEN
  SPEC_TAC(`ring_coset r mO (c:A)`,`x:A->bool`) THEN
  SPEC_TAC(`quotient_ring (r:A ring) mO`,`k:(A->bool) ring`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `ring_sub k (ring_pow k (x:A->bool) (p EXP n)) (ring_1 k) =
    ring_0 k` THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:(A->bool) ring`; `p:num`; `n:num`;
                 `ring_sub k (x:A->bool) (ring_1 k)`; `ring_1 (k:(A->bool)
                   ring)`]
         RING_FRESHMAN_PRIME_POW) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW_ONE] THEN
  ASM_SIMP_TAC[RING_RULE `!(k:B ring) (x:B). x IN ring_carrier k
     ==> ring_add k (ring_sub k x (ring_1 k)) (ring_1 k) = x`] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `ring_pow k (ring_sub k (x:A->bool) (ring_1 k)) (p EXP n) =
    ring_0 k`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:(A->bool) ring`;
                   `ring_pow k (ring_sub k (x:A->bool) (ring_1 k)) (p EXP n)`]
           (RING_RULE `!(k:B ring) (y:B). y IN ring_carrier k /\
                        ring_add k y (ring_1 k) = ring_1 k ==> y = ring_0
                          k`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0]);;

(* ra95_w_cong: iaavoid.ml, class V. *)

let ML_IAC_RA95_W_CONG = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (G:M group) (act:B->M->M)
    (w:num->A) (mO:A->bool) (p:num) (n:num) (i:num) (y:M).
     local_ring r /\ maximal_ideal r mO /\ prime p /\ ring_of_num r p IN mO /\
     module S (G,act) /\
     ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
     i < rr /\ ring_unit r (w i) /\
     y IN group_carrier G /\ ~(y = group_id G) /\
     (!x. x IN group_carrier G
          ==> act (h (ring_sub (powser_ring r {i:num | i < rr})
                 (ring_pow (powser_ring r {i:num | i < rr})
                   (ring_add (powser_ring r {i:num | i < rr})
                     (ring_1 (powser_ring r {i:num | i < rr})) (poly_var r
                       i)) (p EXP n))
                 (poly_const r (ring_pow r (w i) (p EXP n))))) x = group_id G)
     ==> ring_sub r (ring_inv r (w i)) (ring_1 r) IN mO`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ff = ring_sub (powser_ring r {i:num | i < rr})
                 (ring_pow (powser_ring r {i:num | i < rr})
                   (ring_add (powser_ring r {i:num | i < rr})
                     (ring_1 (powser_ring r {i:num | i < rr})) (poly_var r
                       i)) (p EXP n))
                 (poly_const (r:A ring) (ring_pow r ((w:num->A) i) (p EXP
                   n)))` THEN
  SUBGOAL_THEN `(w:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (r:A ring) mO` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(ff:(num->num)->A) IN ring_carrier(powser_ring r {i:num | i <
    rr})`
  ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_1; POWSER_VAR;
      POWSER_CONST; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ff:(num->num)->A) monomial_1 =
                ring_sub r (ring_1 r) (ring_pow r ((w:num->A) i) (p EXP n))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < rr}`]
      RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
       RING_HOMOMORPHISM_1] @
      [RING_SUB; RING_POW; RING_ADD; RING_1; POWSER_VAR; POWSER_CONST;
        IN_ELIM_THM])) THEN
    SUBGOAL_THEN `poly_var (r:A ring) (i:num) monomial_1 = ring_0 r`
      SUBST1_TAC THENL
     [REWRITE_TAC[poly_var; monomial_1] THEN COND_CASES_TAC THEN
       REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num`) THEN REWRITE_TAC[monomial_var]
        THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[poly_const] THEN ASM_SIMP_TAC[RING_ADD_RZERO; RING_1;
      RING_POW_ONE];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub r (ring_1 r) (ring_pow r ((w:num->A) i) (p EXP n))
    IN mO` THENL
   [SUBGOAL_THEN `ring_sub r ((w:num->A) i) (ring_1 r) IN mO` ASSUME_TAC THENL
     [MATCH_MP_TAC ML_IAC_RA95_PE_ROOT THEN MAP_EVERY EXISTS_TAC [`p:num`;
       `n:num`]
       THEN
      ASM_SIMP_TAC[RING_POW; RING_1; IN_RING_IDEAL_SUB_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub r (ring_inv r ((w:num->A) i)) (ring_1 r) =
                  ring_mul r (ring_inv r (w i)) (ring_neg r (ring_sub r (w i)
                    (ring_1 r)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `!(r:A ring) (u:A) (v:A).
        u IN ring_carrier r /\ v IN ring_carrier r /\ ring_mul r v u = ring_1
          r
        ==> ring_sub r v (ring_1 r) =
            ring_mul r v (ring_neg r (ring_sub r u (ring_1 r)))`) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_INV; IN_RING_IDEAL_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (powser_ring (r:A ring) {i:num | i < rr}) ff`
    MP_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    MP_TAC(ISPECL [`r:A ring`; `mO:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB; RING_1; RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(num->num)->A` STRIP_ASSUME_TAC o CONJUNCT2)
    THEN
  UNDISCH_TAC `~(y:M = group_id G)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!q. q IN ring_carrier(powser_ring (r:A ring) {i:num | i < rr})
                    ==> (h:((num->num)->A)->B) q IN ring_carrier S`
                      ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:M) = act ((h:((num->num)->A)->B)
                   (ring_mul (powser_ring (r:A ring) {i:num | i < rr}) ff g))
                     y`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[MODULE_1_SMUL];
    ALL_TAC] THEN
  MP_TAC(ASSUME `ring_homomorphism(powser_ring (r:A ring) {i:num | i <
    rr},(S:B ring))
                   (h:((num->num)->A)->B)`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; MATCH_MP
    MODULE_SMUL th]));;

(* ra84_pow_p_sub1: iaavoid.ml, class V. *)

let ML_IAC_RA84_POW_P_SUB1 = prove
 (`!(R:A ring) m (y:A) p n.
        ring_ideal R m /\ ring_of_num R p IN m /\ y IN ideal_pow R m (n + 1)
        ==> ring_sub R (ring_pow R (ring_add R (ring_1 R) y) p) (ring_1 R)
            IN ideal_pow R m (n + 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ?S:A. S IN ring_carrier R /\
              ring_pow R (ring_add R (ring_1 R) y) k =
              ring_add R (ring_add R (ring_1 R) (ring_mul R (ring_of_num R k)
                y))
                (ring_mul R (ring_mul R y y) S)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 R:A` THEN
      ASM_SIMP_TAC[RING_0; RING_POW_0; RING_OF_NUM_0] THEN RING_TAC;
      FIRST_X_ASSUM(X_CHOOSE_THEN `S:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add R (ring_of_num R k)
                    (ring_mul R S (ring_add R (ring_1 R) (y:A)))` THEN
      REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[ADD1; RING_OF_NUM_ADD; RING_OF_NUM_1; RING_ADD; RING_MUL;
                   RING_OF_NUM; RING_1] THEN
      RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A` STRIP_ASSUME_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (R:A ring) (ring_add R (ring_add R (ring_1 R) (ring_mul R
     (ring_of_num R p) y))
                  (ring_mul R (ring_mul R y y) S)) (ring_1 R) =
    ring_add R (ring_mul R (ring_of_num R p) y) (ring_mul R (ring_mul R y y)
      S)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM] THEN RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `n + 2 = 1 + (n + 1)` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_pow R m ((n + 1) + (n + 1)):A->bool` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
       ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC]]);;

(* ra84_pow_pe_sub1: iaavoid.ml, class V. *)

let ML_IAC_RA84_POW_PE_SUB1 = prove
 (`!(R:A ring) m (y:A) p e.
        ring_ideal R m /\ ring_of_num R p IN m /\ y IN m
        ==> ring_sub R (ring_pow R (ring_add R (ring_1 R) y) (p EXP e))
              (ring_1 R) IN ideal_pow R m (e + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_ADD; RING_1; IDEAL_POW_1] THEN
    SUBGOAL_THEN `ring_sub R (ring_add R (ring_1 R) y) (ring_1 R) = (y:A)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[] THEN RING_TAC; ASM_REWRITE_TAC[]];
    REWRITE_TAC[EXP; ARITH_RULE `SUC e + 1 = e + 2`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_ADD; RING_1] THEN
    ABBREV_TAC
     `a = ring_sub R (ring_pow R (ring_add R (ring_1 R) y) (p EXP e))
            (ring_1 R):A` THEN
    SUBGOAL_THEN
     `ring_pow R (ring_add R (ring_1 R) y) (p EXP e) =
      ring_add R (ring_1 R) (a:A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "a" THEN
      MATCH_MP_TAC(RING_RULE
       `!r z:A. z IN ring_carrier r
                ==> z = ring_add r (ring_1 r) (ring_sub r z (ring_1 r))`) THEN
      ASM_SIMP_TAC[RING_POW; RING_ADD; RING_1];
      MATCH_MP_TAC ML_IAC_RA84_POW_P_SUB1 THEN ASM_REWRITE_TAC[]]]);;

(* ra84_twisted_rel: iaavoid.ml, class V. *)

let ML_IAC_RA84_TWISTED_REL = prove
 (`!(R:A ring) m (y:A) u p e.
        ring_ideal R m /\ ring_of_num R p IN m /\ y IN m /\ ring_unit R u /\
        ring_sub R u (ring_1 R) IN m
        ==> ring_sub R (ring_pow R (ring_add R (ring_1 R) y) (p EXP e))
              (ring_inv R (ring_pow R u (p EXP e))) IN ideal_pow R m (e + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier R /\ (u:A) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; ring_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `m:A->bool`; `y:A`; `p:num`; `e:num`]
    ML_IAC_RA84_POW_PE_SUB1) THEN
  MP_TAC(ISPECL [`R:A ring`; `m:A->bool`; `ring_sub R u (ring_1 R):A`;
                 `p:num`; `e:num`] ML_IAC_RA84_POW_PE_SUB1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add R (ring_1 R) (ring_sub R u (ring_1 R)) = (u:A)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[] THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R (ring_pow R (u:A) (p EXP e))` MP_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow R (ring_add R (ring_1 R) y) (p EXP e) IN ring_carrier R /\
    ring_pow R (u:A) (p EXP e) IN ring_carrier R`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_ADD; RING_1]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow R (ring_add R (ring_1 R) y) (p EXP e):A`,`z:A`) THEN
  SPEC_TAC(`ring_pow R (u:A) (p EXP e)`,`w:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub R z (ring_inv R w) =
    ring_add R (ring_sub R z (ring_1 R))
      (ring_mul R (ring_inv R w) (ring_sub R w (ring_1 R:A)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_inv R (w:A) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL_LINV; RING_MUL_RID; RING_INV;
                 RING_1] THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]
    THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_INV]);;

(* ra85_mp_ideal: iaavoid.ml, class V. *)

let ML_IAC_RA85_MP_IDEAL = prove
 (`!(r:A ring) (s:V->bool) J.
        ring_ideal r J
        ==> ring_ideal (powser_ring r s)
              {q | q IN ring_carrier(powser_ring r s) /\ q monomial_1 IN J}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r:A ring`;
                 `\p:(V->num)->A. p monomial_1`; `J:A->bool`]
    RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM]);;

(* ra85_db: iaavoid.ml, class V. *)

let ML_IAC_RA85_DB = prove
 (`!(r:A ring) rr mr p e i (u:A).
        ring_ideal r mr /\ ring_of_num r p IN mr /\ i < rr /\ ring_unit r u /\
        ring_sub r u (ring_1 r) IN mr
        ==> ring_sub (powser_ring (r:A ring) {i:num | i < rr})
              (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (ring_add
                (powser_ring (r:A ring) {i:num | i < rr}) (ring_1
                  (powser_ring (r:A ring) {i:num | i < rr})) (poly_var r i))
                    (p EXP e))
              (poly_const r (ring_inv r (ring_pow r u (p EXP e))))
            IN ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
              ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
                monomial_1 IN mr} (e + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,(powser_ring (r:A ring) {i:num | i <
    rr})) (poly_const r)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_const r (ring_inv r (ring_pow r u (p EXP e))) =
                ring_inv (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
                  (powser_ring (r:A ring) {i:num | i < rr}) (poly_const r u)
                    (p EXP e))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_UNIT_POW]);
    ALL_TAC] THEN
  MATCH_MP_TAC ML_IAC_RA84_TWISTED_REL THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ML_IAC_RA85_MP_IDEAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[RING_OF_NUM_POWSER_RING; poly_const] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; POWSER_VAR] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(monomial_1 = monomial_var (i:num))` ASSUME_TAC THENL
     [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[ARITH_EQ];
      ASM_REWRITE_TAC[poly_var] THEN ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ring_sub (powser_ring (r:A ring) {i:num | i < rr})
      (poly_const r u) (ring_1 (powser_ring (r:A ring) {i:num | i < rr})) =
                  poly_const r (ring_sub r u (ring_1 r))` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]);
      ASM_SIMP_TAC[IN_ELIM_THM; POWSER_CONST; RING_SUB; RING_1] THEN
      ASM_REWRITE_TAC[poly_const]]]);;

(* ra84_frob_cong: iaavoid.ml, class V. *)

let ML_IAC_RA84_FROB_CONG = prove
 (`!(R:A ring) J (y:A) p e.
        ring_ideal R J /\ ~(ring_1 R IN J) /\ prime p /\
        ring_of_num R p IN J /\ y IN ring_carrier R
        ==> ring_sub R (ring_pow R (ring_add R (ring_1 R) y) (p EXP e))
              (ring_add R (ring_1 R) (ring_pow R y (p EXP e))) IN J`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(quotient_ring R J:(A->bool) ring) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:A ring`; `J:A->bool`; `p:num`]
      RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
    MP_TAC(ISPECL [`R:A ring`; `J:A->bool`; `1`]
      RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_1; DIVIDES_ONE] THEN
    UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R,quotient_ring R J) (ring_coset R
    J:A->A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `J:A->bool`;
                 `ring_pow R (ring_add R (ring_1 R) y) (p EXP e):A`;
                 `ring_add R (ring_1 R) (ring_pow R y (p EXP e)):A`]
    RING_COSET_EQ) THEN
  ASM_SIMP_TAC[RING_POW; RING_ADD; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM)
    THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
    MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_1 th;
    RING_POW; RING_ADD; RING_1]) THEN
  MP_TAC(ISPECL [`quotient_ring R J:(A->bool) ring`; `e:num`;
                 `ring_1(quotient_ring R J):A->bool`; `ring_coset R J (y:A)`]
    FROBENIUS_ADD_POWER) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_POW_ONE]);;

(* ra85_coeff_ideal: iaavoid.ml, class V. *)

let ML_IAC_RA85_COEFF_IDEAL = prove
 (`!(r:A ring) (s:V->bool) J.
        ring_ideal r J
        ==> ring_ideal (powser_ring r s)
              {q | q IN ring_carrier(powser_ring r s) /\ !m. q m IN J}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries] THEN
  REWRITE_TAC[poly_0; poly_const; poly_neg; poly_add; poly_mul; COND_ID] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* ra85_dc: iaavoid.ml, class V. *)

let ML_IAC_RA85_DC = prove
 (`!(r:A ring) rr J p e i (u:A).
        ring_ideal r J /\ ~(ring_1 r IN J) /\ prime p /\ ring_of_num r p IN J
          /\
        i < rr /\ ring_unit r u /\ ring_sub r u (ring_1 r) IN J
        ==> !m. ring_sub (powser_ring (r:A ring) {i:num | i < rr})
                  (ring_sub (powser_ring (r:A ring) {i:num | i < rr})
                    (ring_pow (powser_ring (r:A ring) {i:num | i < rr})
                      (ring_add (powser_ring (r:A ring) {i:num | i < rr})
                        (ring_1 (powser_ring (r:A ring) {i:num | i < rr}))
                          (poly_var r i)) (p EXP e))
                    (poly_const r (ring_inv r (ring_pow r u (p EXP e)))))
                  (ring_pow (powser_ring (r:A ring) {i:num | i < rr})
                    (poly_var r i) (p EXP e)) m IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,(powser_ring (r:A ring) {i:num | i <
    rr})) (poly_const r)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_sub r (ring_pow r (u:A) n) (ring_1 r) IN J`
    ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_1; IN_RING_IDEAL_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r (u:A) n IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub r (ring_mul r u (ring_pow r u n)) (ring_1 r) =
                  ring_add r (ring_mul r u (ring_sub r (ring_pow r u n)
                    (ring_1 r)))
                    (ring_sub r (u:A) (ring_1 r))` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_pow r (u:A) (p EXP e)` THEN
  SUBGOAL_THEN `ring_unit r (v:A) /\ v IN ring_carrier r` STRIP_ASSUME_TAC
    THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_UNIT_POW; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r (ring_1 r) (ring_inv (r:A ring) (v:A)) IN J`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub r (ring_1 r) (ring_inv (r:A ring) (v:A)) =
                  ring_mul r (ring_inv (r:A ring) (v:A)) (ring_sub r v
                    (ring_1 r))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_INV; RING_MUL_LINV; RING_MUL_RID;
       RING_1];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[RING_INV] THEN
      EXPAND_TAC "v" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_var r i IN ring_carrier (powser_ring (r:A ring) {i:num |
    i < rr})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(powser_ring (r:A ring) {i:num | i < rr})`;
     `{q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ !m.
       q m IN J}`; `poly_var r i:(num->num)->A`;
     `p:num`; `e:num`] ML_IAC_RA84_FROB_CONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ML_IAC_RA85_COEFF_IDEAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; POWSER_RING_CLAUSES; poly_1; poly_const] THEN
      DISCH_THEN(MP_TAC o SPEC `monomial_1:num->num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
      REWRITE_TAC[RING_OF_NUM_POWSER_RING; poly_const] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_1
    (powser_ring (r:A ring) {i:num | i < rr})) (poly_const r (ring_inv (r:A
      ring) (v:A))) =
                poly_const r (ring_sub r (ring_1 r) (ring_inv (r:A ring)
                  (v:A)))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_INV]);
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_const r (ring_inv (r:A ring) (v:A)) IN ring_carrier
    (powser_ring (r:A ring) {i:num | i < rr})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POWSER_CONST; RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(powser_ring (r:A ring) {i:num | i < rr})`;
     `ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (ring_add
       (powser_ring (r:A ring) {i:num | i < rr}) (ring_1 (powser_ring (r:A
         ring) {i:num | i < rr})) (poly_var r i)) (p EXP e)`;
     `ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (poly_var r i) (p
       EXP e)`; `poly_const r (ring_inv (r:A ring) (v:A)):(num->num)->A`]
   (RING_RULE `!R:B ring a b c.
      ring_sub R (ring_sub R a c) b =
      ring_add R (ring_sub R a (ring_add R (ring_1 R) b)) (ring_sub R (ring_1
        R) c)`)) THEN
  ASM_SIMP_TAC[RING_POW; RING_ADD; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES]) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN ONCE_REWRITE_TAC[poly_add] THEN
  BETA_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[poly_const] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0]);;

(* ra96_ff_dbdc: iaavoid.ml, class V. *)

let ML_IAC_RA96_FF_DBDC = prove
 (`!(r:A ring) rr (mO:A->bool) p n i (w:num->A).
     maximal_ideal r mO /\ prime p /\ ring_of_num r p IN mO /\ i < rr /\
     ring_unit r (w i) /\ ring_sub r (ring_inv r (w i)) (ring_1 r) IN mO
     ==> ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
       (powser_ring (r:A ring) {i:num | i < rr}) (ring_add (powser_ring (r:A
         ring) {i:num | i < rr}) (ring_1 (powser_ring (r:A ring) {i:num | i <
           rr})) (poly_var r i)) (p EXP n)) (poly_const r (ring_pow r
             ((w:num->A) i) (p EXP n))) IN
         ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
           ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
             monomial_1 IN mO} (n + 1) /\
         !m. ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_sub
           (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow (powser_ring
             (r:A ring) {i:num | i < rr}) (ring_add (powser_ring (r:A ring)
               {i:num | i < rr}) (ring_1 (powser_ring (r:A ring) {i:num | i <
                 rr})) (poly_var r i)) (p EXP n)) (poly_const r (ring_pow r
                   ((w:num->A) i) (p EXP n)))) (ring_pow (powser_ring (r:A
                     ring) {i:num | i < rr}) (poly_var r i) (p EXP n)) m IN
                       mO`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r IN (mO:A->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv r (ring_pow r (ring_inv r ((w:num->A) i)) (p EXP n))
    =
                ring_pow r (w i) (p EXP n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_POW; RING_INV; RING_INV_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `mO:A->bool`; `p:num`; `n:num`;
    `i:num`;
                 `ring_inv r ((w:num->A) i)`] ML_IAC_RA85_DB) THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `mO:A->bool`; `p:num`; `n:num`;
    `i:num`;
                 `ring_inv r ((w:num->A) i)`] ML_IAC_RA85_DC) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_UNIT_INV]);;

(* ra97_g4c: iaavoid.ml, class V. *)

let ML_IAC_RA97_G4C = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B) (w:num->A)
    (G:M group) (act:B->M->M) (mO:A->bool) (p:num) (e:num->num) (N:num)
      (i:num) (y:M).
     local_ring r /\ maximal_ideal r mO /\ prime p /\ ring_of_num r p IN mO /\
     module S (G,act) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i)) (ring_1
                S)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP e i)) x = x) /\
     y IN group_carrier G /\ ~(y = group_id G) /\ i < rr /\ N <= e i
     ==> (!x. x IN group_carrier G ==> act (h (ring_sub (powser_ring (r:A
       ring) {i:num | i < rr}) (ring_pow (powser_ring (r:A ring) {i:num | i <
         rr}) (ring_add (powser_ring (r:A ring) {i:num | i < rr}) (ring_1
           (powser_ring (r:A ring) {i:num | i < rr})) (poly_var r i)) (p EXP
             e i)) (poly_const r (ring_pow r ((w:num->A) i) (p EXP e i))))) x
               = group_id G) /\
         ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
           (powser_ring (r:A ring) {i:num | i < rr}) (ring_add (powser_ring
             (r:A ring) {i:num | i < rr}) (ring_1 (powser_ring (r:A ring)
               {i:num | i < rr})) (poly_var r i)) (p EXP e i)) (poly_const r
                 (ring_pow r ((w:num->A) i) (p EXP e i))) IN ideal_pow
                   (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
                     ring_carrier (powser_ring (r:A ring) {i:num | i < rr})
                       /\ q monomial_1 IN mO} N /\
         !m. ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_sub
           (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow (powser_ring
             (r:A ring) {i:num | i < rr}) (ring_add (powser_ring (r:A ring)
               {i:num | i < rr}) (ring_1 (powser_ring (r:A ring) {i:num | i <
                 rr})) (poly_var r i)) (p EXP e i)) (poly_const r (ring_pow r
                   ((w:num->A) i) (p EXP e i)))) (ring_pow (powser_ring (r:A
                     ring) {i:num | i < rr}) (poly_var r i) (p EXP e i)) m IN
                       mO`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:M. x IN group_carrier (G:M group) ==> (act:B->M->M)
    ((h:((num->num)->A)->B) (ring_sub (powser_ring (r:A ring) {i:num | i <
      rr}) (ring_pow (powser_ring (r:A ring) {i:num | i < rr}) (ring_add
        (powser_ring (r:A ring) {i:num | i < rr}) (ring_1 (powser_ring (r:A
          ring) {i:num | i < rr})) (poly_var r i)) (p EXP e i)) (poly_const r
            (ring_pow r ((w:num->A) i) (p EXP e i))))) x = group_id G`
  ASSUME_TAC THENL
  [X_GEN_TAC `x:M` THEN DISCH_TAC THEN
   MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
     `h:((num->num)->A)->B`; `t:num->B`; `w:num->A`; `G:M group`;
       `act:B->M->M`;
     `\i:num. (p:num) EXP (e:num->num) i`; `i:num`; `x:M`]
       ML_IAC_RA95_FF_ZERO)) THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
    `G:M group`; `act:B->M->M`; `w:num->A`; `mO:A->bool`; `p:num`;
    `(e:num->num) i`; `i:num`; `y:M`] ML_IAC_RA95_W_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `mO:A->bool`; `p:num`; `(e:num->num)
    i`;
    `i:num`; `w:num->A`] ML_IAC_RA96_FF_DBDC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) {i:num | i < rr}`;
    `{q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
      monomial_1 IN (mO:A->bool)}`;
    `N:num`; `(e:num->num) i + 1`] IDEAL_POW_ANTIMONO) THEN
  ANTS_TAC THENL
  [SIMP_TAC[SUBSET; IN_ELIM_THM] THEN UNDISCH_TAC `N <= (e:num->num) i` THEN
   ARITH_TAC;
   REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ra97_js_ideal: iaavoid.ml, class V. *)

let ML_IAC_RA97_JS_IDEAL = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (G:M group) (act:B->M->M).
     module S (G,act) /\ ring_homomorphism(powser_ring (r:A ring) {i:num | i
       < rr},S) h
     ==> ring_ideal (powser_ring (r:A ring) {i:num | i < rr})
           {c | c IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
                !x. x IN group_carrier G ==> act (h c) x = group_id G}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) {i:num | i < rr}`; `S:B ring`;
    `h:((num->num)->A)->B`;
    `module_annihilator (S:B ring) (G:M group,act:B->M->M)`]
    RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; MODULE_ANNIHILATOR_ALT] THEN
  X_GEN_TAC `c:(num->num)->A` THEN
  ASM_CASES_TAC `c IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})`
    THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:((num->num)->A)->B) c IN ring_carrier S` (fun th ->
    REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* ra97_da_js: iaavoid.ml, class V. *)

let ML_IAC_RA97_DA_JS = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B) (w:num->A)
    (G:M group) (act:B->M->M) (mO:A->bool) (p:num) (e:num->num) (N:num) (y:M)
    (k:num) (c:(num->num)->A).
     local_ring r /\ maximal_ideal r mO /\ prime p /\ ring_of_num r p IN mO /\
     module S (G,act) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i)) (ring_1
                S)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP e i)) x = x) /\
     y IN group_carrier G /\ ~(y = group_id G) /\ (!i. i < rr ==> N <= e i) /\
     c IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})
     ==> ?a yy z. a IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})
       /\
                  (!m. ~(a m = ring_0 r)
                       ==> (!i. i < rr ==> m i < p EXP e i) /\
                           (!i. ~(i < rr) ==> m i = 0)) /\
                  yy IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                    rr}) /\
                  (!x. x IN group_carrier G ==> act (h yy) x = group_id G) /\
                  yy IN ideal_pow (powser_ring (r:A ring) {i:num | i < rr})
                    {q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i
                      < rr}) /\ q monomial_1 IN mO} N /\
                  z IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr})
                    /\ (!m. z m IN ideal_pow r mO k) /\
                  c = ring_add (powser_ring (r:A ring) {i:num | i < rr}) a
                    (ring_add (powser_ring (r:A ring) {i:num | i < rr}) yy
                      z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `rr:num`; `\i:num. (p:num) EXP
    (e:num->num) i`;
    `\i:num. ring_sub (powser_ring (r:A ring) {i:num | i < rr}) (ring_pow
      (powser_ring (r:A ring) {i:num | i < rr}) (ring_add (powser_ring (r:A
        ring) {i:num | i < rr}) (ring_1 (powser_ring (r:A ring) {i:num | i <
          rr})) (poly_var r i)) (p EXP e i)) (poly_const r (ring_pow r
            ((w:num->A) i) (p EXP e i)))`; `mO:A->bool`;
    `{cq | cq IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
           !x. x IN group_carrier (G:M group)
               ==> (act:B->M->M) ((h:((num->num)->A)->B) cq) x = group_id G}
                 INTER
     ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
       ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q monomial_1
         IN (mO:A->bool)} N`;
    `c:(num->num)->A`; `k:num`] ML_IAC_RA85_DA)) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC RING_IDEAL_INTER THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
      `h:((num->num)->A)->B`;
      `G:M group`; `act:B->M->M`] ML_IAC_RA97_JS_IDEAL) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
      `t:num->B`;
      `w:num->A`; `G:M group`; `act:B->M->M`; `mO:A->bool`; `p:num`;
        `e:num->num`;
      `N:num`; `i:num`; `y:M`] ML_IAC_RA97_G4C) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ASM_REWRITE_TAC[]];
   ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->A` (X_CHOOSE_THEN `yy:(num->num)->A`
    (X_CHOOSE_THEN `z:(num->num)->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`a:(num->num)->A`; `yy:(num->num)->A`;
    `z:(num->num)->A`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER; IN_ELIM_THM]) THEN ASM_REWRITE_TAC[]
    THEN
  X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(INST [`a:(num->num)->A`,`p:(num->num)->A`]
    (ISPECL [`r:A ring`; `{i:num | i < rr}`; `m:num->num`] POWSER_MONOMIALS))
      THEN
  ASM_REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[]);;

(* ra97_coef_mpow: iaavoid.ml, class V. *)

let ML_IAC_RA97_COEF_MPOW = prove
 (`!(r:A ring) rr (mO:A->bool) (N:num) (q:(num->num)->A).
     noetherian_ring r /\ ring_ideal r mO /\
     q IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ (!m. q m
       IN ideal_pow r mO N)
     ==> q IN ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
       ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q monomial_1
         IN mO} N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:A ring) {i:num | i < rr}) {q | q
    IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q monomial_1
      IN (mO:A->bool)}`
  ASSUME_TAC THENL
  [MP_TAC(BETA_RULE(ISPECL [`powser_ring (r:A ring) {i:num | i < rr}`; `r:A
    ring`; `\p:(num->num)->A. p monomial_1`;
     `mO:A->bool`] RING_IDEAL_HOMOMORPHIC_PREIMAGE)) THEN
   ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
   ALL_TAC] THEN
  SUBGOAL_THEN `?G0:A->bool. FINITE G0 /\ G0 SUBSET ideal_pow r mO N /\ G0
    SUBSET ring_carrier r /\
                             ideal_generated r G0 = ideal_pow r mO N`
                               STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[GSYM FINITELY_GENERATED_IDEAL_SUBSET] THEN
   ASM_SMT_TAC[noetherian_ring; RING_IDEAL_IDEAL_POW];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < rr}`; `G0:A->bool`;
    `q:(num->num)->A`] ML_IAC_RA86_DF) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `!s t (x:(num->num)->A). s SUBSET t ==> x IN s ==> x
    IN t`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]
    THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `IMAGE (poly_const (r:A ring):A->(num->num)->A) (ideal_pow r mO
    N)` THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; POWSER_CONST] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN CONJ_TAC THENL
  [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
   ASM_REWRITE_TAC[poly_const]]);;

(* ra97_js_sub: iaavoid.ml, class V. *)

let ML_IAC_RA97_JS_SUB = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B)
   (tb:(num->num)->B)
    (w:num->A) (E:(num->num)->bool) (G:M group) (e:A->M->M) (act:B->M->M) n
      (v:num->M)
    (mO:A->bool) (p:num) (ex:num->num) (N:num) (y:M) (j0:num).
     local_ring r /\ noetherian_ring r /\ maximal_ideal r mO /\ prime p /\
     ring_of_num r p IN mO /\
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP ex i)) x = x) /\
     (!m. (!i. i < rr ==> m i < p EXP ex i) /\ (!i. ~(i < rr) ==> m i = 0)
       ==> m IN E) /\
     y IN group_carrier G /\ ~(y = group_id G) /\ (!i. i < rr ==> N <= ex i)
       /\ j0 < n
     ==> {c | c IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
              !x. x IN group_carrier G ==> act (h c) x = group_id G}
         SUBSET ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
           ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
             monomial_1 IN mO} N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `c:(num->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
    `t:num->B`;
    `w:num->A`; `G:M group`; `act:B->M->M`; `mO:A->bool`; `p:num`;
      `ex:num->num`;
    `N:num`; `y:M`; `N:num`; `c:(num->num)->A`] ML_IAC_RA97_DA_JS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->A` (X_CHOOSE_THEN `yy:(num->num)->A`
    (X_CHOOSE_THEN `z:(num->num)->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(!q. q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
    rr}) ==> (h:((num->num)->A)->B) q IN ring_carrier S) /\
                (!b x. b IN ring_carrier S /\ x IN group_carrier G
                       ==> (act:B->M->M) b x IN group_carrier G) /\
                (v:num->M) j0 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[MODULE_SMUL];
    ASM_SIMP_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `(act:B->M->M) ((h:((num->num)->A)->B) z) ((v:num->M) j0) IN
                module_ideal_product (r:A ring) (G:M group,e:A->M->M)
                  (ideal_pow r (mO:A->bool) N) (group_carrier G)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
    `h:((num->num)->A)->B`;
     `G:M group`; `e:A->M->M`; `act:B->M->M`; `ideal_pow r (mO:A->bool) N`;
     `z:(num->num)->A`; `(v:num->M) j0`] ML_IAC_RA97_COEF_MIP) THEN
   ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
   ALL_TAC] THEN
  SUBGOAL_THEN `(act:B->M->M) ((h:((num->num)->A)->B) a) ((v:num->M) j0) =
                group_inv G (act (h z) (v j0))` ASSUME_TAC THENL
  [SUBGOAL_THEN `group_mul (G:M group) ((act:B->M->M) ((h:((num->num)->A)->B)
    a)
                   ((v:num->M) j0)) (act (h z) (v j0)) = group_id G` MP_TAC
                     THENL
   [UNDISCH_TAC `!x:M. x IN group_carrier (G:M group)
                  ==> (act:B->M->M) ((h:((num->num)->A)->B) c) x = group_id
                    G` THEN
    UNDISCH_TAC `c = ring_add (powser_ring (r:A ring) {i:num | i < rr}) a
      (ring_add (powser_ring (r:A ring) {i:num | i < rr}) yy z)` THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `(v:num->M) j0`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_ADD_SMUL)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
      RING_ADD]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!m. (a:(num->num)->A) m IN ideal_pow r mO N` ASSUME_TAC THENL
  [MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
    `h:((num->num)->A)->B`;
     `t:num->B`; `tb:(num->num)->B`; `w:num->A`; `E:(num->num)->bool`;
     `a:(num->num)->A`; `G:M group`; `e:A->M->M`; `act:B->M->M`; `n:num`;
       `v:num->M`;
     `ideal_pow r (mO:A->bool) N`; `j0:num`] ML_IAC_RA87_DE_MODULE) THEN
   ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,e:A->M->M)`; `ideal_pow r
      (mO:A->bool) N`;
      `group_carrier (G:M group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
      SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `(a:(num->num)->A) IN ideal_pow (powser_ring (r:A ring) {i:num
    | i < rr})
                  {q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                    rr}) /\ q monomial_1 IN (mO:A->bool)} N /\
                (z:(num->num)->A) IN ideal_pow (powser_ring (r:A ring) {i:num
                  | i < rr})
                  {q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                    rr}) /\ q monomial_1 IN mO} N`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC ML_IAC_RA97_COEF_MPOW THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
   ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
    `c:(num->num)->A`
    then SUBST1_TAC th else failwith "c") THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) {i:num | i < rr}`; `{q | q IN
    ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q monomial_1 IN
      (mO:A->bool)}`;
    `N:num`] RING_IDEAL_IDEAL_POW) THEN
  REWRITE_TAC[ring_ideal] THEN STRIP_TAC THEN
  REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]);;

(* ra98_v_nz: iaavoid.ml, class V. *)

let ML_IAC_RA98_V_NZ = prove
 (`!(r:A ring) (S:B ring) (tb:(num->num)->B) (E:(num->num)->bool) (G:M group)
    (e:A->M->M) (act:B->M->M) n (v:num->M) (b0:num->num) (j0:num).
     module S (G,act) /\ module r (G,e) /\ local_ring r /\
     (!b. tb b IN ring_carrier S) /\ b0 IN E /\ j0 < n /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k)))))
     ==> ~(v j0 = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ISPEC `G:M group` GROUP_ID)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (e:A->M->M) (ring_0 r) x = group_id G) /\
    (!a. a IN ring_carrier r ==> e a (group_id G) = group_id G) /\
    (!a. a IN ring_carrier S ==> (act:B->M->M) a (group_id G) = group_id G) /\
    (!a x. a IN ring_carrier S /\ x IN group_carrier G ==> act a x IN
      group_carrier G)`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_0_SMUL]; ASM_SMT_TAC[MODULE_SMUL_ID];
    ASM_SMT_TAC[MODULE_SMUL_ID]; ASM_SMT_TAC[MODULE_SMUL]];
   ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`RESTRICTION ((E:(num->num)->bool) CROSS {j:num | j < n})
       (\k:(num->num)#num. ring_0 (r:A ring))`;
    `RESTRICTION ((E:(num->num)->bool) CROSS {j:num | j < n})
       (\k:(num->num)#num. if k = (b0,j0) then ring_1 (r:A ring) else ring_0
         r)`]) THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; NOT_IMP] THEN
    CONJ_TAC THENL
  [REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION; RING_0];
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `group_sum (G:M group) ((E:(num->num)->bool) CROSS
      {j:num | j < n})
                          (\k:(num->num)#num. group_id G)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]] THEN MATCH_MP_TAC
      GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM];
    SIMP_TAC[RESTRICTION] THEN MESON_TAC[RING_0; RING_1];
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `group_sum (G:M group) ((E:(num->num)->bool) CROSS
      {j:num | j < n})
                          (\k:(num->num)#num. group_id G)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]] THEN MATCH_MP_TAC
      GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`b:num->num`; `j:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_CASES_TAC `(b:num->num) = b0 /\ (j:num) = j0` THEN ASM_REWRITE_TAC[]
      THENL
    [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN ASM_SIMP_TAC[RING_1];
     ASM_SIMP_TAC[]]];
   DISCH_THEN(MP_TAC o C AP_THM `(b0:num->num,j0:num)`) THEN
   ASM_REWRITE_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM] THEN
   MP_TAC(MATCH_MP LOCAL_IMP_NONTRIVIAL_RING (ASSUME `local_ring (r:A
     ring)`)) THEN
   REWRITE_TAC[TRIVIAL_RING_10] THEN MESON_TAC[]]);;

(* ra97_fg: iaavoid.ml, class V. *)

let ML_IAC_RA97_FG = prove
 (`!(r:A ring) (S:B ring) (tb:(num->num)->B) (E:(num->num)->bool) (G:M group)
    (e:A->M->M) (act:B->M->M) n (v:num->M).
     module S (G,act) /\ module r (G,e) /\
     (!b. tb b IN ring_carrier S) /\ FINITE E /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k)))))
     ==> finitely_generated_module r (G,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[finitely_generated_module]
    THEN
  EXISTS_TAC `IMAGE (\k. (act:B->M->M) (tb (FST k)) (v (SND k)))
                    ((E:(num->num)->bool) CROSS {j:num | j < n})` THEN
  SUBGOAL_THEN `IMAGE (\k. (act:B->M->M) (tb (FST k)) (v (SND k)))
                  ((E:(num->num)->bool) CROSS {j:num | j < n})
                SUBSET group_carrier (G:M group)` ASSUME_TAC THENL
  [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
    IN_ELIM_THM] THEN
   ASM_SMT_TAC[MODULE_SMUL];
   ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:M) IN group_carrier G`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->num)#num->A` STRIP_ASSUME_TAC o
    CONJUNCT1) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:M group,e:A->M->M)`;
    `IMAGE (\k. (act:B->M->M) (tb (FST k)) (v (SND k)))
           ((E:(num->num)->bool) CROSS {j:num | j < n})`]
             SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
  [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num->num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_SMUL_GEN) THEN REWRITE_TAC[SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM];
   MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
   MAP_EVERY EXISTS_TAC [`b:num->num`; `j:num`] THEN ASM_REWRITE_TAC[]]);;

(* ra96_de_module_sum: iaavoid.ml, class V. *)

let ML_IAC_RA96_DE_MODULE_SUM = prove
 (`!(r:A ring) rr (S:B ring) h t tb w E (a:num->(num->num)->A) (G:M group)
   (e:A->M->M)
    (act:B->M->M) n (v:num->M) J.
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring r {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     ring_ideal r J /\
     (!j. j < n
          ==> a j IN ring_carrier(powser_ring r {i:num | i < rr}) /\
              (!m. ~(a j m = ring_0 r) ==> m IN E)) /\
     group_sum G {j:num | j < n} (\j. act (h (a j)) (v j)) IN
       module_ideal_product r (G,e) J (group_carrier G)
     ==> !j m. j < n ==> a j m IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> ?C:(num->num)->(num->num)->A. (!m b. C m b IN
    ring_carrier (r:A ring)) /\
                (!m b. ~(C m b = ring_0 r) ==> monomial_divides b m) /\
                (!m. m IN E ==> ring_unit r (C m m)) /\
                (h:((num->num)->A)->B) ((a:num->(num->num)->A) j) =
                ring_sum (S:B ring) (E:(num->num)->bool)
                  (\b. ring_mul S
                        (h (poly_const r
                             (ring_sum r E (\m. ring_mul r (a j m) (C m b)))))
                        ((tb:(num->num)->B) b))` MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
      `t:num->B`; `tb:(num->num)->B`; `w:num->A`; `E:(num->num)->bool`;
      `(a:num->(num->num)->A) j`] ML_IAC_RA86_MT_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN
      ACCEPT_TAC];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `cc:num->(num->num)->(num->num)->A`)] THEN
  SUBGOAL_THEN `!j m. j < n ==> (a:num->(num->num)->A) j m IN ring_carrier r`
    ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`jj:num`; `mm:num->num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->(num->num)->A) jj IN ring_carrier (powser_ring (r:A
      ring) {i:num | i < rr})`
     MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,S)
    (\x:A. (h:((num->num)->A)->B) (poly_const r x))` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `powser_ring (r:A ring) {i:num | i < rr}` THEN
    ASM_REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] o check (fun th -> rand(concl th) =
      `\x:A. (h:((num->num)->A)->B) (poly_const r x)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!b j. j < n ==> (act:B->M->M) ((tb:(num->num)->B) b)
    ((v:num->M) j) IN group_carrier G`
   ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SMT_TAC[MODULE_SMUL];
     ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G ((E:(num->num)->bool) CROSS {j:num | j < n})
      (\k. (e:A->M->M) (ring_sum r E (\m. ring_mul r ((a:num->(num->num)->A)
        (SND k) m) ((cc:num->(num->num)->(num->num)->A) (SND k) m (FST
          k:num->num)))) ((act:B->M->M) (tb (FST k)) ((v:num->M) (SND k)))) =
    group_sum G {j:num | j < n} (\j. act (h ((a:num->(num->num)->A) j)) (v
      j))`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:M group`; `E:(num->num)->bool`; `n:num`;
      `\(b:num->num) (j:num). (e:A->M->M)
          (ring_sum r E (\m. ring_mul r ((a:num->(num->num)->A) j m)
             ((cc:num->(num->num)->(num->num)->A) j m b)))
          ((act:B->M->M) (tb b) ((v:num->M) j))`] ML_IAC_RA96_CROSS_SUM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SMT_TAC[MODULE_SMUL;
          RING_SUM]];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `jj:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
      [CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `jj:num` th) (ASSUME `(jj:num)
        < n`))))]) o
      check (fun th -> can (find_term ((=)
        `cc:num->(num->num)->(num->num)->A`)) (concl th))) THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_RING_SUM_SMUL) o
      rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUM]; DISCH_THEN SUBST1_TAC]
      THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_SMUL) THEN
    MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:M group`; `e:A->M->M`;
      `(E:(num->num)->bool) CROSS {j:num | j < n}`;
      `\k. (act:B->M->M) (tb (FST k:num->num)) ((v:num->M) (SND k))`;
      `J:A->bool`; `\k:(num->num)#num. ring_sum r E (\m. ring_mul r
        ((a:num->(num->num)->A) (SND k) m)
          ((cc:num->(num->num)->(num->num)->A) (SND k) m (FST k:num->num)))`]
            ML_IAC_RA87_COORDS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; RING_SUM] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  MAP_EVERY X_GEN_TAC [`jj:num`; `m:num->num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(m:num->num) IN E` THENL
   [MP_TAC(ISPECL [`r:A ring`; `E:(num->num)->bool`;
      `(cc:num->(num->num)->(num->num)->A) jj`; `(a:num->(num->num)->A) jj`;
        `J:A->bool`]
      ML_IAC_RA85_DE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY(W(fun (_,w) -> if can (find_term ((=)
        `monomial_divides:(num->num)->(num->num)->bool`)) w
                         then ASM_MESON_TAC[] else NO_TAC)) THEN
      X_GEN_TAC `b:num->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(b:num->num),(jj:num)` o check (fun th ->
        can (find_term ((=) `J:A->bool`)) (concl th) && is_forall(concl th) &&
        can (find_term ((=) `FST:(num->num)#num->num->num`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ASM_SMT_TAC[IN_RING_IDEAL_0]]);;

(* ra98_split: iaavoid.ml, class V. *)

let ML_IAC_RA98_SPLIT = prove
 (`!(R:C ring) (S:B ring) (h:C->B) (G:M group) (act:B->M->M) a yy z x.
     module S (G,act) /\ ring_homomorphism(R,S) h /\
     a IN ring_carrier R /\ yy IN ring_carrier R /\ z IN ring_carrier R /\
     (!x. x IN group_carrier G ==> act (h yy) x = group_id G) /\
     x IN group_carrier G
     ==> act (h (ring_add R a (ring_add R yy z))) x =
         group_mul G (act (h a) x) (act (h z) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN ring_carrier (R:C ring) ==> (h:C->B) q IN
    ring_carrier S`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `G:M group`; `act:B->M->M`] MODULE_ADD_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
    RING_ADD]) THEN
  SUBGOAL_THEN `(act:B->M->M) ((h:C->B) z) x IN group_carrier G` ASSUME_TAC
    THENL
  [ASM_SMT_TAC[MODULE_SMUL]; ASM_SIMP_TAC[GROUP_MUL_LID]]);;

(* ra98_rel_k: iaavoid.ml, class V. *)

let ML_IAC_RA98_REL_K = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B)
   (tb:(num->num)->B)
    (w:num->A) (E:(num->num)->bool) (G:M group) (e:A->M->M) (act:B->M->M) n
      (v:num->M)
    (mO:A->bool) (p:num) (ex:num->num) (y:M).
     local_ring r /\ noetherian_ring r /\ maximal_ideal r mO /\ prime p /\
     ring_of_num r p IN mO /\
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP ex i)) x = x) /\
     (!m. (!i. i < rr ==> m i < p EXP ex i) /\ (!i. ~(i < rr) ==> m i = 0)
       ==> m IN E) /\
     y IN group_carrier G /\ ~(y = group_id G)
     ==> !(c:num->(num->num)->A) k.
           (!j. j < n ==> c j IN ring_carrier (powser_ring (r:A ring) {i:num
             | i < rr})) /\
           group_sum G {j:num | j < n} (\j. act (h (c j)) (v j)) = group_id G
           ==> !j x. j < n /\ x IN group_carrier G
                     ==> act (h (c j)) x IN
                         module_ideal_product r (G,e) (ideal_pow r mO k)
                           (group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:num->(num->num)->A`; `k:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!q. q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
    rr}) ==> (h:((num->num)->A)->B) q IN ring_carrier S) /\
                (!b x. b IN ring_carrier S /\ x IN group_carrier G
                       ==> (act:B->M->M) b x IN group_carrier G) /\
                (module_ideal_product (r:A ring) (G:M group,e:A->M->M)
                  (ideal_pow r (mO:A->bool) k) (group_carrier G)) subgroup_of
                    G /\
                (!q x. q IN ring_carrier (powser_ring (r:A ring) {i:num | i <
                  rr}) /\ (!m. q m IN ideal_pow r mO k) /\
                       x IN group_carrier G ==> act (h q) x IN
                         module_ideal_product (r:A ring) (G:M
                           group,e:A->M->M) (ideal_pow r (mO:A->bool) k)
                             (group_carrier G))`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[MODULE_SMUL];
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,e:A->M->M)`; `ideal_pow r
      (mO:A->bool) k`;
      `group_carrier (G:M group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP
      SUBMODULE_IMP_SUBGROUP);
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
      `h:((num->num)->A)->B`;
      `G:M group`; `e:A->M->M`; `act:B->M->M`; `ideal_pow r (mO:A->bool) k`]
        ML_IAC_RA97_COEF_MIP) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!j. ?a yy z. j < n ==>
       a IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
       (!m. ~(a m = ring_0 r)
            ==> (!i. i < rr ==> m i < p EXP ex i) /\ (!i. ~(i < rr) ==> m i =
              0)) /\
       yy IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
       (!x. x IN group_carrier G ==> (act:B->M->M) ((h:((num->num)->A)->B)
         yy) x = group_id G) /\
       yy IN ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
         ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
           monomial_1 IN (mO:A->bool)} 0 /\
       z IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ (!m. z
         m IN ideal_pow r mO k) /\
       (c:num->(num->num)->A) j = ring_add (powser_ring (r:A ring) {i:num | i
         < rr}) a (ring_add (powser_ring (r:A ring) {i:num | i < rr}) yy z)`
  MP_TAC THENL
  [X_GEN_TAC `j:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC
    THEN
   MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
     `h:((num->num)->A)->B`; `t:num->B`;
     `w:num->A`; `G:M group`; `act:B->M->M`; `mO:A->bool`; `p:num`;
       `ex:num->num`; `0`;
     `y:M`; `k:num`; `(c:num->(num->num)->A) j`] ML_IAC_RA97_DA_JS) THEN
   ASM_SIMP_TAC[LE_0];
   REWRITE_TAC[SKOLEM_THM] THEN
   DISCH_THEN(X_CHOOSE_THEN `a:num->(num->num)->A` (X_CHOOSE_THEN
     `yy:num->(num->num)->A`
     (X_CHOOSE_THEN `z:num->(num->num)->A` (LABEL_TAC "D"))))] THEN
  SUBGOAL_THEN
   `(!j. j < n
         ==> a j IN ring_carrier(powser_ring r {i:num | i < rr}) /\
             (!m. ~(a j m = ring_0 r) ==> m IN E)) /\
    (!j. j < n ==> (z:num->(num->num)->A) j IN ring_carrier (powser_ring (r:A
      ring) {i:num | i < rr}) /\
                   (!m. z j m IN ideal_pow r mO k)) /\
    (!j x. j < n /\ x IN group_carrier G
           ==> (act:B->M->M) ((h:((num->num)->A)->B) ((c:num->(num->num)->A)
             j)) x =
               group_mul G (act (h ((a:num->(num->num)->A) j)) x) (act (h (z
                 j)) x))`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REMOVE_THEN "D" (MP_TAC o SPEC
     `j:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SMT_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REMOVE_THEN "D" (MP_TAC o SPEC
      `j:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `x:M`] THEN STRIP_TAC THEN
    REMOVE_THEN "D" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `(c:num->(num->num)->A) j` then SUBST1_TAC th else
        failwith "c") THEN
    MATCH_MP_TAC(ISPECL [`powser_ring (r:A ring) {i:num | i < rr}`; `S:B
      ring`] ML_IAC_RA98_SPLIT) THEN ASM_SIMP_TAC[]];
   ALL_TAC] THEN
  REMOVE_THEN "D" (K ALL_TAC) THEN
  SUBGOAL_THEN `group_sum G {j:num | j < n}
                  (\j. (act:B->M->M) ((h:((num->num)->A)->B)
                    ((z:num->(num->num)->A) j))
                         ((v:num->M) j)) IN module_ideal_product (r:A ring)
                           (G:M group,e:A->M->M) (ideal_pow r (mO:A->bool) k)
                             (group_carrier G)` ASSUME_TAC THENL
  [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G {j:num | j < n}
                  (\j. (act:B->M->M) ((h:((num->num)->A)->B)
                    ((a:num->(num->num)->A) j))
                         ((v:num->M) j)) IN module_ideal_product (r:A ring)
                           (G:M group,e:A->M->M) (ideal_pow r (mO:A->bool) k)
                             (group_carrier G)` ASSUME_TAC THENL
  [SUBGOAL_THEN `group_sum G {j:num | j < n}
                  (\j. (act:B->M->M) ((h:((num->num)->A)->B)
                    ((a:num->(num->num)->A) j))
                         ((v:num->M) j)) =
                 group_inv G (group_sum G {j:num | j < n}
                  (\j. act (h ((z:num->(num->num)->A) j)) (v j)))` SUBST1_TAC
                    THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_SUM] THEN
    UNDISCH_TAC `group_sum G {j:num | j < n}
      (\j. (act:B->M->M) ((h:((num->num)->A)->B) ((c:num->(num->num)->A) j))
        ((v:num->M) j)) =
      group_id G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `group_sum G {j:num | j < n}
      (\j. group_mul G ((act:B->M->M) ((h:((num->num)->A)->B)
        ((a:num->(num->num)->A) j))
                          ((v:num->M) j)) (act (h ((z:num->(num->num)->A) j))
                            (v j)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
     MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN SIMP_TAC[FINITE_RESTRICT;
       FINITE_NUMSEG_LT] THEN
     CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
     REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!j m. j < n ==> (a:num->(num->num)->A) j m IN ideal_pow r mO
    k`
  ASSUME_TAC THENL
  [MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
    `h:((num->num)->A)->B`;
     `t:num->B`; `tb:(num->num)->B`; `w:num->A`; `E:(num->num)->bool`;
     `a:num->(num->num)->A`; `G:M group`; `e:A->M->M`; `act:B->M->M`;
       `n:num`; `v:num->M`;
     `ideal_pow r (mO:A->bool) k`] ML_IAC_RA96_DE_MODULE_SUM) THEN
   ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
   ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:M`] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ra97_rel: iaavoid.ml, class V. *)

let ML_IAC_RA97_REL = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B)
   (tb:(num->num)->B)
    (w:num->A) (E:(num->num)->bool) (G:M group) (e:A->M->M) (act:B->M->M) n
      (v:num->M)
    (mO:A->bool) (p:num) (ex:num->num) (y:M).
     local_ring r /\ noetherian_ring r /\ maximal_ideal r mO /\ prime p /\
     ring_of_num r p IN mO /\
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP ex i)) x = x) /\
     (!m. (!i. i < rr ==> m i < p EXP ex i) /\ (!i. ~(i < rr) ==> m i = 0)
       ==> m IN E) /\
     y IN group_carrier G /\ ~(y = group_id G)
     ==> !(c:num->(num->num)->A).
           (!j. j < n ==> c j IN ring_carrier (powser_ring (r:A ring) {i:num
             | i < rr}))
           ==> (group_sum G {j:num | j < n} (\j. act (h (c j)) (v j)) =
             group_id G <=>
                !j. j < n
                    ==> c j IN {q | q IN ring_carrier (powser_ring (r:A ring)
                      {i:num | i < rr}) /\
                                    !x. x IN group_carrier G ==> act (h q) x
                                      = group_id G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:num->(num->num)->A` THEN
    DISCH_TAC THEN
  EQ_TAC THENL
  [DISCH_TAC THEN X_GEN_TAC `j0:num` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
   CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   X_GEN_TAC `x:M` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`r:A ring`; `(G:M group,e:A->M->M)`; `mO:A->bool`;
     `(act:B->M->M) ((h:((num->num)->A)->B) ((c:num->(num->num)->A) j0)) x`]
     KRULL_INTERSECTION_LOCAL) THEN
   REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `S:B ring`; `tb:(num->num)->B`;
     `E:(num->num)->bool`;
      `G:M group`; `e:A->M->M`; `act:B->M->M`; `n:num`; `v:num->M`]
        ML_IAC_RA97_FG)
        THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:M group,e:A->M->M)`; `mO:A->bool`;
      `k:num`; `0`]
      MODULE_IDEAL_POW_ADD) THEN
    ASM_SIMP_TAC[MODULE_IDEAL_POW_0; ADD_CLAUSES; MAXIMAL_IMP_RING_IDEAL;
      FST] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
      `t:num->B`; `tb:(num->num)->B`; `w:num->A`; `E:(num->num)->bool`; `G:M
        group`;
     `e:A->M->M`; `act:B->M->M`; `n:num`; `v:num->M`; `mO:A->bool`; `p:num`;
       `ex:num->num`; `y:M`] ML_IAC_RA98_REL_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:num->(num->num)->A`; `k:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
   DISCH_TAC THEN
   TRANS_TAC EQ_TRANS `group_sum G {j:num | j < n} (\j. group_id (G:M
     group))` THEN
   CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]] THEN
   MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
   X_GEN_TAC `j:num` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
   STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ra98_g4: iaavoid.ml, class V. *)

let ML_IAC_RA98_G4 = prove
 (`!(r:A ring) rr (S:B ring) (h:((num->num)->A)->B) (t:num->B)
   (tb:(num->num)->B)
    (w:num->A) (E:(num->num)->bool) (G:M group) (e:A->M->M) (act:B->M->M) n
      (v:num->M)
    (mO:A->bool) (p:num) (ex:num->num) (N:num).
     local_ring r /\ noetherian_ring r /\ maximal_ideal r mO /\ prime p /\
     ring_of_num r p IN mO /\
     module S (G,act) /\ module r (G,e) /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> act (h (poly_const r c)) x = e c x) /\
     ring_homomorphism(powser_ring (r:A ring) {i:num | i < rr},S) h /\
     (!i. i < rr
          ==> ring_unit r (w i) /\ t i IN ring_carrier S /\
              h (poly_var r i) =
              ring_sub S (ring_mul S (h (poly_const r (w i))) (t i))
                (ring_1 S)) /\
     (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
     (!b x. x < rr
            ==> tb (\i. if i = x then b i + 1 else b i) =
                ring_mul S (t x) (tb b)) /\
     FINITE E /\ (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
     (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr}) /\
     (!j. j < n ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < n}) c /\
                   (!k. k IN E CROSS {j:num | j < n}
                        ==> c k IN ring_carrier r) /\
                   x = group_sum G (E CROSS {j:num | j < n})
                        (\k. e (c k) (act (tb (FST k)) (v (SND k))))) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> act (ring_pow S (t i) (p EXP ex i)) x = x) /\
     (!m. (!i. i < rr ==> m i < p EXP ex i) /\ (!i. ~(i < rr) ==> m i = 0)
       ==> m IN E) /\
     (!i. i < rr ==> N <= ex i) /\ ~(n = 0)
     ==> ring_ideal (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
       ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ !x. x IN
         group_carrier G ==> act (h q) x = group_id G} /\
         {q | q IN ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\
           !x. x IN group_carrier G ==> act (h q) x = group_id G} SUBSET
         ideal_pow (powser_ring (r:A ring) {i:num | i < rr}) {q | q IN
           ring_carrier (powser_ring (r:A ring) {i:num | i < rr}) /\ q
             monomial_1 IN mO} N /\
         (!x. x IN group_carrier G
              ==> ?c. (!j. j < n ==> c j IN ring_carrier (powser_ring (r:A
                ring) {i:num | i < rr})) /\
                      x = group_sum G {j:num | j < n} (\j. act (h (c j)) (v
                        j))) /\
         (!c. (!j. j < n ==> c j IN ring_carrier (powser_ring (r:A ring)
           {i:num | i < rr}))
              ==> (group_sum G {j:num | j < n} (\j. act (h (c j)) (v j)) =
                group_id G <=>
                   !j. j < n ==> c j IN {q | q IN ring_carrier (powser_ring
                     (r:A ring) {i:num | i < rr}) /\ !x. x IN group_carrier G
                       ==> act (h q) x = group_id G}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((v:num->M) 0 = group_id G)` ASSUME_TAC THENL
  [MATCH_MP_TAC(ISPECL [`r:A ring`; `S:B ring`; `tb:(num->num)->B`;
    `E:(num->num)->bool`;
     `G:M group`; `e:A->M->M`; `act:B->M->M`; `n:num`; `v:num->M`; `\i:num.
       0`; `0`]
     ML_IAC_RA98_V_NZ) THEN
   ASM_REWRITE_TAC[LT_NZ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   ASM_SMT_TAC[LT_NZ; EXP_EQ_0; PRIME_IMP_NZ];
   ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
    `h:((num->num)->A)->B`;
     `G:M group`; `act:B->M->M`] ML_IAC_RA97_JS_IDEAL) THEN ASM_REWRITE_TAC[];
   MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`; `h:((num->num)->A)->B`;
     `t:num->B`; `tb:(num->num)->B`;
      `w:num->A`; `E:(num->num)->bool`; `G:M group`; `e:A->M->M`;
        `act:B->M->M`; `n:num`; `v:num->M`;
      `mO:A->bool`; `p:num`; `ex:num->num`; `N:num`; `(v:num->M) 0`; `0`]
        ML_IAC_RA97_JS_SUB) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_NZ]; DISCH_THEN
     ACCEPT_TAC];
   MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
     `h:((num->num)->A)->B`; `t:num->B`; `tb:(num->num)->B`;
      `w:num->A`; `E:(num->num)->bool`; `G:M group`; `e:A->M->M`;
        `act:B->M->M`; `n:num`; `v:num->M`] ML_IAC_RA97_GEN) THEN
          ASM_REWRITE_TAC[];
   MATCH_MP_TAC(ISPECL [`r:A ring`; `rr:num`; `S:B ring`;
     `h:((num->num)->A)->B`; `t:num->B`; `tb:(num->num)->B`;
      `w:num->A`; `E:(num->num)->bool`; `G:M group`; `e:A->M->M`;
        `act:B->M->M`; `n:num`; `v:num->M`;
      `mO:A->bool`; `p:num`; `ex:num->num`; `(v:num->M) 0`] ML_IAC_RA97_REL)
        THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_NZ]]);;

(* ra90_unit_view: iaavoid.ml, class K. *)

let ML_IAC_RA90_UNIT_VIEW = prove
 (`!L. ~(L = 0)
       ==> (!u. u IN group_carrier(unit_group(integer_mod_ring L)) <=>
                ?a. u = &a /\ a < L /\ coprime(a,L)) /\
           (!a b. ring_mul (integer_mod_ring L) (&a) (&b) = &((a * b) MOD
             L))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `0 < L` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
    INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM] THEN X_GEN_TAC `u:int` THEN
    EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `num_of_int u` THEN
    MP_TAC(SPEC `u:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM th]) THEN
      REWRITE_TAC[th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; GSYM num_coprime]) THEN
      ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; GSYM
      num_coprime]]);;

(* ra102_diam_crt: iaavoid.ml, class K. *)

let ML_IAC_RA102_DIAM_CRT = prove
 (`!N (Q:num->bool) (Tp:num->bool).
     ~(N = 0) /\ ~(nproduct Q I = 0) /\ coprime(N,nproduct Q I) /\
     nproduct Tp I divides N
     ==> (!d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp
              ==> d rem &N IN cohcarrier_tw_diamonds_at N Tp) /\
         (!d'. d' IN cohcarrier_tw_diamonds_at N Tp
               ==> ?d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N
                 Q) Tp /\
                       d rem &N = d')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_diamonds_at; cohcarrier_tw_level; IN_ELIM_THM]
    THEN
  SPEC_TAC(`nproduct Q I`,`pq:num`) THEN SPEC_TAC(`nproduct Tp I`,`pt:num`)
    THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `~((pt:num) = 0) /\ ~((m:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `((pt:num) * (m:num)) DIV pt = m /\ ((pt * m) * (pq:num)) DIV
    pt = m * pq`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT]; ALL_TAC] THEN
  MP_TAC(SPEC `((pt:num) * (m:num)) * (pq:num)` ML_IAC_RA90_UNIT_VIEW) THEN
  MP_TAC(SPEC `(pt:num) * (m:num)` ML_IAC_RA90_UNIT_VIEW) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
    THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)
      MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ; GSYM num_congruent] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `(a:num) MOD ((pt:num) * (m:num))` THEN
      ASM_REWRITE_TAC[MOD_LT_EQ; MULT_EQ_0; COPRIME_LMOD] THEN
      ASM_MESON_TAC[COPRIME_RMUL];
      MP_TAC(SPECL [`(a:num) MOD (pt * m)`; `a:num`; `pt:num`; `m:num`;
        `pq:num`]
       (NUMBER_RULE `!x a pt m pq:num. (x == a) (mod (pt * m)) /\
                     (a == 1) (mod (m * pq)) ==> (x == 1) (mod m)`)) THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL]];
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)
      MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM num_congruent] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(pt:num) * m`; `pq:num`; `b:num`; `1:num`]
           CHINESE_REMAINDER_USUAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `&((x:num) MOD (((pt:num) * (m:num)) * (pq:num))):int` THEN
    REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ; GSYM num_congruent] THEN
    SUBGOAL_THEN `((x:num) MOD (((pt:num) * (m:num)) * (pq:num)) == x) (mod
      ((pt * m) * pq))`
      ASSUME_TAC THENL [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `(x:num) MOD (((pt:num) * (m:num)) * (pq:num))` THEN
      ASM_REWRITE_TAC[MOD_LT_EQ; MULT_EQ_0; COPRIME_LMOD] THEN
      MP_TAC(SPECL [`x:num`; `b:num`; `(pt:num) * m`; `pq:num`]
       (NUMBER_RULE `!x b n q:num. (x == b) (mod n) /\ coprime(b,n) /\
                     (x == 1) (mod q) ==> coprime(x,n * q)`)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`(x:num) MOD ((pt * m) * pq)`; `x:num`; `b:num`; `pt:num`;
                    `m:num`; `pq:num`]
       (NUMBER_RULE `!y x b pt m pq:num. (y == x) (mod ((pt * m) * pq)) /\
                     (x == b) (mod (pt * m)) /\ (b == 1) (mod m) /\
                     (x == 1) (mod pq) /\ coprime(pt * m,pq)
                     ==> (y == 1) (mod (m * pq))`)) THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
      REWRITE_TAC[MOD_MOD] THEN
      SUBGOAL_THEN `(x:num) MOD ((pt:num) * (m:num)) = (b:num) MOD (pt * m)`
        SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM CONG]; ASM_SIMP_TAC[MOD_LT]]]]);;

(* ra102_span_stable: iaavoid.ml, class K. *)

let ML_IAC_RA102_SPAN_STABLE = prove
 (`!(A:A ring) (G:B group) (e:A->B->B) s.
     module A (G,e) /\ s SUBSET group_carrier G /\
     (!a x. a IN ring_carrier A /\ x IN s ==> e a x IN s)
     ==> module_span A (G,e) s = group_carrier(subgroup_generated G s)`,
  (* Library/modules.ml *)
  ACCEPT_TAC MODULE_SPAN_SCALAR_CLOSED_SUBGROUP);;

(* ra103_qtransfer: iaavoid.ml, class V. *)

let ML_IAC_RA103_QTRANSFER = prove
 (`!(r:R ring) (G:X group) (e:R->X->X) (GN:Y group) (eN:R->Y->Y) (h:X->Y)
    (nD:X->bool) (nQ:X->bool).
     module r (G,e) /\ module r (GN,eN) /\ submodule r (G,e) nD /\
     module_homomorphism r ((G,e),(GN,eN)) h /\
     (!v. v IN group_carrier GN ==> ?x. x IN group_carrier G /\ h x = v) /\
     (!x. x IN group_carrier G /\ h x = group_id GN ==> x IN nQ)
     ==> ?fq. module_homomorphism r
                (quotient_module (G,e) nD,quotient_module (GN,eN) (IMAGE h
                  nD)) fq /\
              (!x. x IN group_carrier G
                   ==> fq (right_coset G nD x) = right_coset GN (IMAGE h nD)
                     (h x)) /\
              (!z. z IN group_carrier(quotient_group GN (IMAGE h nD))
                   ==> ?y. y IN group_carrier(quotient_group G nD) /\ fq y =
                     z) /\
              (!y. y IN group_carrier(quotient_group G nD) /\
                   fq y = group_id(quotient_group GN (IMAGE h nD))
                   ==> ?x. x IN nQ /\ y = right_coset G nD x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `submodule r (GN:Y group,eN:R->Y->Y) (IMAGE (h:X->Y) nD)`
    ASSUME_TAC
  THENL [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
         EXISTS_TAC `(G:X group,e:R->X->X)` THEN ASM_REWRITE_TAC[]; ALL_TAC]
           THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `(GN:Y group,eN:R->Y->Y)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `(G:X group,e:R->X->X)`)) THEN
  SUBGOAL_THEN `(IMAGE (h:X->Y) nD) normal_subgroup_of GN /\ nD
    normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (h:X->Y) nD) subgroup_of GN /\ nD subgroup_of G /\
                (!y:X. y IN nD ==> y IN group_carrier G)` STRIP_ASSUME_TAC
                  THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP;
     subgroup_of];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism"))
        THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
                        ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G ==> (h:X->Y) x IN group_carrier GN`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))
          THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:X group`; `e:R->X->X`; `nD:X->bool`;
    `FST(quotient_module (GN:Y group,eN:R->Y->Y) (IMAGE (h:X->Y) nD))`;
    `SND(quotient_module (GN:Y group,eN:R->Y->Y) (IMAGE (h:X->Y) nD))`;
    `\x:X. right_coset (GN:Y group) (IMAGE (h:X->Y) nD) (h x)`]
    QUOTIENT_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:X. right_coset (GN:Y group) (IMAGE (h:X->Y) nD) (h
       x)) =
                    right_coset GN (IMAGE h nD) o h` SUBST1_TAC
      THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(GN:Y group,eN:R->Y->Y)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:R ring`; `GN:Y group`; `eN:R->Y->Y`; `IMAGE (h:X->Y)
        nD`]
        MODULE_EPIMORPHISM_RIGHT_COSET) THEN
      ASM_REWRITE_TAC[quotient_module; module_epimorphism] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; quotient_module] THEN
      X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:X) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      MP_TAC(ISPECL [`GN:Y group`; `IMAGE (h:X->Y) nD`; `(h:X->Y) y`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `fq:(X->bool)->(Y->bool)` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[QUOTIENT_GROUP;
    QUOTIENT_GROUP_ID] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:Y->bool` THEN X_GEN_TAC `v:Y` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:Y`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `right_coset (G:X group) nD x` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:X->bool` THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `x:X`
    THEN
  STRIP_TAC THEN
  (FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) ORELSE
    ALL_TAC) THEN
  SUBGOAL_THEN `right_coset (GN:Y group) (IMAGE (h:X->Y) nD) (h x) = IMAGE h
    nD`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(x:X) IN
     group_carrier G`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:X->Y) x IN IMAGE h nD` MP_TAC THENL
   [MP_TAC(ISPECL [`GN:Y group`; `IMAGE (h:X->Y) nD`; `(h:X->Y) x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y0:X) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G (y0:X) IN group_carrier G /\
                group_mul G (group_inv G y0) (x:X) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  EXISTS_TAC `group_mul G (group_inv G y0) (x:X)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LINV];
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC;
      GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_LID]]);;

(* ra103_img_diff: iaavoid.ml, class V. *)

let ML_IAC_RA103_IMG_DIFF = prove
 (`!(G:X group) (H:Y group) (h:X->Y) (a:I->X->X) (b:J->Y->Y) (m:I->J)
    (D:I->bool) (D':J->bool).
     group_homomorphism(G,H) h /\
     (!v. v IN group_carrier H ==> ?x. x IN group_carrier G /\ h x = v) /\
     (!d x. d IN D /\ x IN group_carrier G ==> a d x IN group_carrier G) /\
     (!d x. d IN D /\ x IN group_carrier G ==> h (a d x) = b (m d) (h x)) /\
     (!d. d IN D ==> m d IN D') /\
     (!d'. d' IN D' ==> ?d. d IN D /\ m d = d')
     ==> IMAGE h (group_carrier(subgroup_generated G
           {y | ?d x. d IN D /\ x IN group_carrier G /\
                      y = group_mul G (a d x) (group_inv G x)})) =
         group_carrier(subgroup_generated H
           {y | ?d x. d IN D' /\ x IN group_carrier H /\
                      y = group_mul H (b d x) (group_inv H x)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G ==> (h:X->Y) x IN group_carrier H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))
          THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
                        ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
  W(MP_TAC o PART_MATCH (rand o rand) SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE
    o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:Y` THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(m:I->J) d`; `(h:X->Y) x'`] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    FIRST_X_ASSUM(MP_TAC o SPEC `d:J`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:I` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x':Y`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_mul G ((a:I->X->X) d0 x0) (group_inv G x0)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
      MAP_EVERY EXISTS_TAC [`d0:I`; `x0:X`] THEN ASM_REWRITE_TAC[]]]);;

(* ra104_psiq_fq: iaavoid.ml, class V. *)

let ML_IAC_RA104_PSIQ_FQ = prove
 (`!(r:R ring) (s:S ring) (j:R->S) (G:X group) (e:S->X->X) (GN:Y group)
    (eN:R->Y->Y) (ad:I->S) (DQ:I->bool) (nD:X->bool) (nQ:X->bool) (nN:Y->bool)
    (h:X->Y).
     ring_homomorphism (r,s) j /\ module s (G,e) /\ module r (GN,eN) /\
     submodule s (G,e) nD /\ (!d. d IN DQ ==> ad d IN ring_carrier s) /\
     nQ = group_carrier(subgroup_generated G
            {y | ?d x. d IN DQ /\ x IN group_carrier G /\
                       y = group_mul G (e (ad d) x) (group_inv G x)}) /\
     module_homomorphism r ((G,\c. e (j c)),(GN,eN)) h /\
     (!v. v IN group_carrier GN ==> ?x. x IN group_carrier G /\ h x = v) /\
     (!x. x IN group_carrier G ==> (h x = group_id GN <=> x IN nQ)) /\
     IMAGE h nD = nN
     ==> ?fq. group_homomorphism (quotient_group G nD,quotient_group GN nN)
       fq /\
              (!c y. c IN ring_carrier r /\ y IN group_carrier(quotient_group
                G nD)
                     ==> fq (SND(quotient_module (G,e) nD) (j c) y) =
                         SND(quotient_module (GN,eN) nN) c (fq y)) /\
              (!z. z IN group_carrier(quotient_group GN nN)
                   ==> ?y. y IN group_carrier(quotient_group G nD) /\ fq y =
                     z) /\
              (!d y. d IN DQ /\ y IN group_carrier(quotient_group G nD)
                     ==> fq (SND(quotient_module (G,e) nD) (ad d) y) = fq y)
                       /\
              (!y. y IN group_carrier(quotient_group G nD) /\
                   fq y = group_id(quotient_group GN nN)
                   ==> y IN group_carrier(subgroup_generated (quotient_group
                     G nD)
                         {z | ?d y. d IN DQ /\
                                    y IN group_carrier(quotient_group G nD) /\
                                    z = group_mul (quotient_group G nD)
                                         (SND(quotient_module (G,e) nD) (ad
                                           d) y)
                                         (group_inv (quotient_group G nD)
                                           y)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `IMAGE (h:X->Y) nD = nN` THEN DISCH_THEN(SUBST_ALL_TAC o SYM)
    THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL (ASSUME `module (s:S ring) (G:X
    group,e:S->X->X)`)) THEN
  SUBGOAL_THEN `module r (G:X group,\c. (e:S->X->X) ((j:R->S) c))` ASSUME_TAC
    THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:S ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:X group,\c. (e:S->X->X) ((j:R->S) c)) nD`
    ASSUME_TAC
  THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `s:S ring`; `j:R->S`; `G:X group`;
     `e:S->X->X`;
      `nD:X->bool`] SUBMODULE_RESTRICT_SCALARS) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (G:X group,GN:Y group) h` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `G:X group`; `\c. (e:S->X->X) ((j:R->S)
     c)`;
      `GN:Y group`; `eN:R->Y->Y`; `h:X->Y`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
   [GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV]) THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G ==> (h:X->Y) x IN group_carrier GN`
    (LABEL_TAC "hin") THENL
   [UNDISCH_TAC `group_homomorphism (G:X group,GN:Y group) h` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!d x. d IN DQ /\ x IN group_carrier G
                ==> (e:S->X->X) ((ad:I->S) d) x IN group_carrier G`
                  (LABEL_TAC "aqin")
  THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(ad:I->S) d IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nD normal_subgroup_of (G:X group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:X group`; `nD:X->bool`] ABELIAN_GROUP_NORMAL_SUBGROUP)
     THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`; `nD:X->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G /\ (h:X->Y) x = group_id GN ==> x
    IN nQ`
    ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN MP_TAC(SPEC `x:X` (ASSUME `!x:X. x IN group_carrier G
      ==> ((h:X->Y) x = group_id GN <=> x IN nQ)`)) THEN MESON_TAC[];
        ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:X group`; `\c. (e:S->X->X) ((j:R->S) c)`;
    `GN:Y group`; `eN:R->Y->Y`; `h:X->Y`; `nD:X->bool`; `nQ:X->bool`]
    ML_IAC_RA103_QTRANSFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fq:(X->bool)->(Y->bool)` (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fqrc") (CONJUNCTS_THEN2 (LABEL_TAC "fqon")
      (LABEL_TAC "fqker"))))) THEN
  REWRITE_TAC[quotient_module; module_homomorphism] THEN STRIP_TAC THEN
  EXISTS_TAC `fq:(X->bool)->(Y->bool)` THEN
  REWRITE_TAC[quotient_module] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    (
   MAP_EVERY X_GEN_TAC [`d:I`; `y:X->bool`] THEN STRIP_TAC THEN
     UNDISCH_TAC `y IN group_carrier(quotient_group (G:X group) nD)` THEN
     SIMP_TAC[QUOTIENT_GROUP; ASSUME `nD normal_subgroup_of (G:X group)`] THEN
     REWRITE_TAC[IN_ELIM_THM] THEN
     DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
       THEN
     SUBGOAL_THEN `(ad:I->S) d IN ring_carrier s` ASSUME_TAC THENL
      [MATCH_MP_TAC(ASSUME `!d:I. d IN DQ ==> (ad:I->S) d IN ring_carrier s`)
        THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     MP_TAC(SPECL [`(ad:I->S) d`; `x:X`] (MATCH_MP QUOTIENT_MODULE_SMUL
       (CONJ (ASSUME `module (s:S ring) (G:X group,e:S->X->X)`)
             (ASSUME `submodule (s:S ring) (G:X group,e:S->X->X) nD`)))) THEN
     ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN SUBST1_TAC THEN
     SUBGOAL_THEN `(e:S->X->X) ((ad:I->S) d) x IN group_carrier G` ASSUME_TAC
       THENL
      [USE_THEN "aqin" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC] THEN
     USE_THEN "fqrc" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `x:X IN
       group_carrier G`);
       MATCH_MP th (ASSUME `(e:S->X->X) ((ad:I->S) d) x IN group_carrier
         G`)]) THEN
     AP_TERM_TAC THEN
     SUBGOAL_THEN `group_mul G ((e:S->X->X) ((ad:I->S) d) x) (group_inv G x)
       IN nQ`
       ASSUME_TAC THENL
      [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
         lhs(concl th) = `nQ:X->bool`)) THEN
       MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN CONJ_TAC THENL
        [SIMP_TAC[GROUP_MUL; GROUP_INV; ASSUME `x:X IN group_carrier G`;
           ASSUME `(e:S->X->X) ((ad:I->S) d) x IN group_carrier G`];
         REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `d:I` THEN EXISTS_TAC `x:X`
           THEN
         ASM_REWRITE_TAC[]];
       ALL_TAC] THEN
     SUBGOAL_THEN `(h:X->Y) (group_mul G ((e:S->X->X) ((ad:I->S) d) x)
         (group_inv G x)) = group_id GN` MP_TAC THENL
      [MP_TAC(SPEC `group_mul G ((e:S->X->X) ((ad:I->S) d) x) (group_inv G x)`
         (ASSUME `!x:X. x IN group_carrier G ==> ((h:X->Y) x = group_id GN
           <=> x IN nQ)`))
       THEN ANTS_TAC THENL
        [SIMP_TAC[GROUP_MUL; GROUP_INV; ASSUME `x:X IN group_carrier G`;
           ASSUME `(e:S->X->X) ((ad:I->S) d) x IN group_carrier G`];
         DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC] THEN
     SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL
         (ASSUME `group_homomorphism (G:X group,GN:Y group) h`);
       MATCH_MP GROUP_HOMOMORPHISM_INV
         (ASSUME `group_homomorphism (G:X group,GN:Y group) h`);
       GROUP_INV; ASSUME `x:X IN group_carrier G`;
       ASSUME `(e:S->X->X) ((ad:I->S) d) x IN group_carrier G`] THEN
     REWRITE_TAC[GSYM group_div] THEN
     USE_THEN "hin" (fun th -> SIMP_TAC[GROUP_DIV_EQ_ID;
       MATCH_MP th (ASSUME `x:X IN group_carrier G`);
       MATCH_MP th (ASSUME `(e:S->X->X) ((ad:I->S) d) x IN group_carrier
         G`)]));
    (
   X_GEN_TAC `y:X->bool` THEN
     DISCH_THEN(fun th -> USE_THEN "fqker" (fun k -> MP_TAC(MATCH_MP k th)))
       THEN
     DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
       THEN
     MP_TAC(BETA_RULE(ISPECL [`G:X group`; `quotient_group (G:X group) nD`;
       `right_coset (G:X group) nD`; `\(d:I) (x:X). (e:S->X->X) ((ad:I->S) d)
         x`;
       `\(d:I) (y:X->bool). group_setmul (G:X group) nD (IMAGE ((e:S->X->X)
         ((ad:I->S) d)) y)`;
       `\d:I. d`; `DQ:I->bool`; `DQ:I->bool`] ML_IAC_RA103_IMG_DIFF)) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN FIRST_ASSUM
          ACCEPT_TAC;
         SIMP_TAC[QUOTIENT_GROUP; ASSUME `nD normal_subgroup_of (G:X group)`]
           THEN
         REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
         USE_THEN "aqin" ACCEPT_TAC;
         REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
         MATCH_MP_TAC(MATCH_MP QUOTIENT_MODULE_SMUL
           (CONJ (ASSUME `module (s:S ring) (G:X group,e:S->X->X)`)
                 (ASSUME `submodule (s:S ring) (G:X group,e:S->X->X) nD`)))
                   THEN
         CONJ_TAC THENL
          [MATCH_MP_TAC(ASSUME `!d:I. d IN DQ ==> (ad:I->S) d IN ring_carrier
            s`) THEN
           FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC];
         REWRITE_TAC[];
         MESON_TAC[]];
       ALL_TAC] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC FUN_IN_IMAGE THEN
     UNDISCH_TAC `x:X IN nQ` THEN
     FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
       lhs(concl th) = `nQ:X->bool`)) THEN
     DISCH_THEN ACCEPT_TAC)]);;

(* ra103_hmap: iaavoid.ml, class V. *)

let ML_IAC_RA103_HMAP = prove
 (`!(s:S ring) (r:R ring) (j:R->S) (G:X group) (e:S->X->X) (GT:T group)
    (eT:S->T->T) (GN:Y group) (eN:R->Y->Y) (nQ:X->bool) (zphi:(X->bool)->T)
    (psi:Y->T).
     ring_homomorphism (r,s) j /\ module s (G,e) /\ module s (GT,eT) /\
     module r (GN,eN) /\ submodule s (G,e) nQ /\
     module_isomorphism s (quotient_module (G,e) nQ,(GT,eT)) zphi /\
     module_isomorphism r ((GN,eN),(GT,\c. eT (j c))) psi
     ==> ?h. module_homomorphism r ((G,\c. e (j c)),(GN,eN)) h /\
             (!v. v IN group_carrier GN ==> ?x. x IN group_carrier G /\ h x =
               v) /\
             (!x. x IN group_carrier G ==> (h x = group_id GN <=> x IN nQ)) /\
             (!x. x IN group_carrier G ==> psi (h x) = zphi (right_coset G nQ
               x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let [rh;m1;m2;m3;sq;iz;ip] = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [rh;m1;m2;m3;sq] THEN LABEL_TAC "iz" iz THEN
    LABEL_TAC "ip" ip) THEN
  SUBGOAL_THEN `module r (GT:T group,\c. (eT:S->T->T) ((j:R->S) c))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:S ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g = \y:T. @x:Y. x IN group_carrier GN /\ psi x = y` THEN
  SUBGOAL_THEN `!y:T. y IN group_carrier GT ==> (g:T->Y) y IN group_carrier
    GN /\
                       psi (g y) = y` (LABEL_TAC "gi") THENL
   [X_GEN_TAC `y:T` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "ip" (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [module_isomorphism]) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `GN:Y group`; `eN:R->Y->Y`; `GT:T group`;
    `\c. (eT:S->T->T) ((j:R->S) c)`; `psi:Y->T`; `g:T->Y`]
      MODULE_ISOMORPHISM_INVERSE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  EXISTS_TAC `(g:T->Y) o (zphi:(X->bool)->T) o right_coset (G:X group) nQ`
    THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G:X group,\c. (e:S->X->X) ((j:R->S) c)),
      (quotient_group G nQ,\c:R. SND(quotient_module (G,e) nQ) ((j:R->S) c)))
      (right_coset G nQ) /\
    module_homomorphism r ((quotient_group G nQ,\c:R. SND(quotient_module
      (G,e) nQ) ((j:R->S) c)),
      (GT:T group,\c. (eT:S->T->T) ((j:R->S) c))) (zphi:(X->bool)->T)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
    EXISTS_TAC `s:S ring` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`; `nQ:X->bool`]
        MODULE_EPIMORPHISM_RIGHT_COSET) THEN
      ASM_REWRITE_TAC[quotient_module; module_epimorphism] THEN SIMP_TAC[];
      USE_THEN "iz" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [module_isomorphism] o
        REWRITE_RULE[quotient_module]) THEN
      REWRITE_TAC[quotient_module]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism (quotient_group (G:X group) nQ,GT:T group)
                  (zphi:(X->bool)->T)` (LABEL_TAC "zi") THENL
   [USE_THEN "iz" (MP_TAC o REWRITE_RULE[quotient_module]) THEN
    SIMP_TAC[module_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism (GN:Y group,GT:T group) (psi:Y->T)`
    (LABEL_TAC "pi")
  THENL [USE_THEN "ip" MP_TAC THEN SIMP_TAC[module_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `nQ subgroup_of (G:X group) /\ nQ normal_subgroup_of G`
    STRIP_ASSUME_TAC
  THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`; `nQ:X->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`G:X group`; `nQ:X->bool`]
        ABELIAN_GROUP_NORMAL_SUBGROUP) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`]
          MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:Y->T) (group_id GN) = group_id GT /\
                (zphi:(X->bool)->T) nQ = group_id GT /\
                nQ IN group_carrier(quotient_group (G:X group) nQ)`
                  STRIP_ASSUME_TAC
  THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pi" (MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_ISOMORPHISM])
       THEN
      SIMP_TAC[group_homomorphism];
      USE_THEN "zi" (MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_ISOMORPHISM])
        THEN
      ASM_SIMP_TAC[group_homomorphism; QUOTIENT_GROUP_ID];
      MP_TAC(ISPEC `quotient_group (G:X group) nQ` GROUP_ID) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G
                ==> right_coset G nQ x IN group_carrier(quotient_group G nQ)
                  /\
                    (zphi:(X->bool)->T) (right_coset G nQ x) IN group_carrier
                      GT`
    (LABEL_TAC "rcin") THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "zi" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(GT:T group,\c. (eT:S->T->T) ((j:R->S) c))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(quotient_group G nQ,\c:R. SND(quotient_module (G:X
        group,e:S->X->X) nQ) ((j:R->S) c))` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism"))
          THEN
      SIMP_TAC[module_isomorphism]];
    X_GEN_TAC `v:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(psi:Y->T) v IN group_carrier GT` ASSUME_TAC THENL
     [USE_THEN "pi" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
       REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "zi" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(psi:Y->T) v`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:X->bool` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      MP_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:X` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      is_var(lhand(concl th)))) THEN
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `right_coset G nQ (x:X) IN group_carrier(quotient_group G
      nQ) /\
                  (zphi:(X->bool)->T) (right_coset G nQ x) IN group_carrier
                    GT`
    STRIP_ASSUME_TAC THENL [USE_THEN "rcin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:T->Y) (zphi (right_coset G nQ (x:X))) = group_id GN <=>
                  (zphi:(X->bool)->T) (right_coset G nQ x) = group_id GT`
                    SUBST1_TAC
    THENL
     [EQ_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM `psi:Y->T`) THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN
        MP_TAC(ISPEC `group_id (GN:Y group)` (ASSUME
          `!x:Y. x IN group_carrier GN ==> (g:T->Y) (psi x) = x`)) THEN
        REWRITE_TAC[GROUP_ID] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBST1_TAC(SYM(ASSUME `(zphi:(X->bool)->T) nQ = group_id GT`)) THEN
    TRANS_TAC EQ_TRANS `right_coset G nQ (x:X) = nQ` THEN CONJ_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "zi" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `right_coset G nQ (x:X) IN group_carrier(quotient_group G
      nQ) /\
                  (zphi:(X->bool)->T) (right_coset G nQ x) IN group_carrier
                    GT`
    STRIP_ASSUME_TAC THENL [USE_THEN "rcin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ra104_psiq_h: iaavoid.ml, class V. *)

let ML_IAC_RA104_PSIQ_H = prove
 (`!(r:R ring) (s:S ring) (j:R->S) (G:X group) (e:S->X->X) (GT:T group)
    (eT:S->T->T) (GN:Y group) (eN:R->Y->Y) (ad:I->S) (bN:I->Y->Y) (m:I->I)
    (D:I->bool) (D':I->bool) (nQ:X->bool) (zphi:(X->bool)->T) (psi:Y->T).
     ring_homomorphism (r,s) j /\ module s (G,e) /\ module s (GT,eT) /\
     module r (GN,eN) /\ submodule s (G,e) nQ /\
     module_isomorphism s (quotient_module (G,e) nQ,(GT,eT)) zphi /\
     module_isomorphism r ((GN,eN),(GT,\c. eT (j c))) psi /\
     (!d. d IN D ==> ad d IN ring_carrier s) /\
     (!d x. d IN D /\ x IN group_carrier GN
            ==> psi (bN (m d) x) = eT (ad d) (psi x)) /\
     (!d x. d IN D' /\ x IN group_carrier GN ==> bN d x IN group_carrier GN)
       /\
     (!d. d IN D ==> m d IN D') /\ (!d'. d' IN D' ==> ?d. d IN D /\ m d = d')
     ==> ?h. module_homomorphism r ((G,\c. e (j c)),(GN,eN)) h /\
             (!v. v IN group_carrier GN ==> ?x. x IN group_carrier G /\ h x =
               v) /\
             (!x. x IN group_carrier G ==> (h x = group_id GN <=> x IN nQ)) /\
             IMAGE h (group_carrier(subgroup_generated G
               {y | ?d x. d IN D /\ x IN group_carrier G /\
                          y = group_mul G (e (ad d) x) (group_inv G x)})) =
             group_carrier(subgroup_generated GN
               {y | ?d x. d IN D' /\ x IN group_carrier GN /\
                          y = group_mul GN (bN d x) (group_inv GN x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:S ring`; `r:R ring`; `j:R->S`; `G:X group`; `e:S->X->X`;
    `GT:T group`; `eT:S->T->T`; `GN:Y group`; `eN:R->Y->Y`; `nQ:X->bool`;
    `zphi:(X->bool)->T`; `psi:Y->T`] ML_IAC_RA103_HMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:X->Y` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `h:X->Y` THEN ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL (ASSUME `module (s:S ring) (G:X
    group,e:S->X->X)`)) THEN
  SUBGOAL_THEN `group_homomorphism (G:X group,GN:Y group) h` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `G:X group`; `\c. (e:S->X->X) ((j:R->S)
     c)`;
      `GN:Y group`; `eN:R->Y->Y`; `h:X->Y`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:X. x IN group_carrier G ==> (h:X->Y) x IN group_carrier GN`
    (LABEL_TAC "hin") THENL
   [UNDISCH_TAC `group_homomorphism (G:X group,GN:Y group) h` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN group_carrier GN /\ y IN group_carrier GN /\
                      (psi:Y->T) x = psi y ==> x = y` (LABEL_TAC "pinj") THENL
   [UNDISCH_TAC `module_isomorphism r ((GN:Y group,eN:R->Y->Y),
       (GT:T group,\c. (eT:S->T->T) ((j:R->S) c))) psi` THEN
    DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS o
      REWRITE_RULE[module_isomorphism; GROUP_ISOMORPHISM]); ALL_TAC] THEN
  SUBGOAL_THEN `!a y. a IN ring_carrier s /\ y IN
    group_carrier(quotient_group G nQ)
                ==> (zphi:(X->bool)->T) (group_setmul G nQ (IMAGE
                  ((e:S->X->X) a) y)) =
                    (eT:S->T->T) a (zphi y)` (LABEL_TAC "zlin") THENL
   [UNDISCH_TAC `module_isomorphism s (quotient_module (G:X group,e:S->X->X)
     nQ,
       (GT:T group,eT:S->T->T)) zphi` THEN
    REWRITE_TAC[quotient_module; module_isomorphism; module_homomorphism] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nQ normal_subgroup_of (G:X group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:X group`; `nQ:X->bool`] ABELIAN_GROUP_NORMAL_SUBGROUP)
     THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`; `nQ:X->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d x. d IN D /\ x IN group_carrier G
                ==> (h:X->Y) ((e:S->X->X) ((ad:I->S) d) x) =
                    (bN:I->Y->Y) ((m:I->I) d) (h x)` (LABEL_TAC "heq") THENL
   [MAP_EVERY X_GEN_TAC [`d:I`; `x:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ad:I->S) d IN ring_carrier s /\ (m:I->I) d IN D'`
      STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:S->X->X) ((ad:I->S) (d:I)) (x:X) IN group_carrier G`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:X->Y) (x:X) IN group_carrier GN /\
                  h ((e:S->X->X) ((ad:I->S) (d:I)) x) IN group_carrier GN`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(bN:I->Y->Y) ((m:I->I) d) ((h:X->Y) x) IN group_carrier GN`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`s:S ring`; `G:X group`; `e:S->X->X`; `nQ:X->bool`]
      QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`(ad:I->S) d`; `x:X`])
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "zlin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`G:X group`; `GN:Y group`; `h:X->Y`;
    `\d:I x:X. (e:S->X->X) ((ad:I->S) d) x`; `bN:I->Y->Y`; `m:I->I`;
      `D:I->bool`;
    `D':I->bool`] ML_IAC_RA103_IMG_DIFF)) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ra105_qm: iaavoid.ml, class V. *)

let ML_IAC_RA105_QM = prove
 (`!(M:B group#(A->B->B)) n.
     FST(quotient_module M n) = quotient_group (FST M) n /\
     SND(quotient_module M n) = (\a c. group_setmul (FST M) n (IMAGE (SND M
       a) c))`,
  REWRITE_TAC[FORALL_PAIR_THM; quotient_module; FST; SND]);;

(* ra79_diam_mul: iaavoid.ml, class K. *)

let ML_IAC_RA79_DIAM_MUL = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) d d' f.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     module r (V,e) /\
     d IN group_carrier(unit_group(integer_mod_ring M)) /\
     d' IN group_carrier(unit_group(integer_mod_ring M)) /\
     f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
     ==> cohcarrier_diamond M H d' (cohcarrier_diamond M H d f) =
         cohcarrier_diamond M H (ring_mul (integer_mod_ring M) d d') f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  MP_TAC(SPECL [`M:num`; `d':int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring M)
     ((group_mul (special_linear_group integer_ring) s t:int^2^2)$2$2) =
    ring_mul (integer_mod_ring M) d d'`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "d'"] THEN
    UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 M` THEN
    SPEC_TAC(`t:int^2^2`,`t:int^2^2`) THEN
    SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_COMPONENT; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_REM] THEN REWRITE_TAC[INT_REM_EQ] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) s t:int^2^2 IN
    congruence_subgroup_0 M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_diamond_raw M H s (f:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `s:int^2^2`]
      COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `d:int`; `s:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `d':int`; `t:int^2^2`;
                 `cohcarrier_diamond_raw M H s (f:int^2^2->B)`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `ring_mul (integer_mod_ring M) d d'`;
                 `group_mul (special_linear_group integer_ring) s t:int^2^2`;
                 `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_MUL THEN
  ASM_REWRITE_TAC[]);;

(* ra79_loc_act_frac: iaavoid.ml, class K. *)

let ML_IAC_RA79_LOC_ACT_FRAC = prove
 (`!R s (M:B group#(A->B->B)) P x a.
     ring_multsys R s /\ module R M /\ P IN ring_carrier R /\
     x IN group_carrier(FST M) /\ a IN s
     ==> SND(module_localization R s M) (ring_fractionate R s P)
           (module_localequiv R s M (x,a)) =
         module_localequiv R s M (SND M P x,a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 R IN (s:A->bool) /\ a IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_fractionate; RING_MUL_LID]);;

(* ra79_ml_diam_mul: iaavoid.ml, class K. *)

let ML_IAC_RA79_ML_DIAM_MUL = prove
 (`!(r:R ring) M (H:int->bool) S (k:K ring) (alg:R->K) thetabar d d' y.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     d IN group_carrier(unit_group(integer_mod_ring M)) /\
     d' IN group_carrier(unit_group(integer_mod_ring M)) /\
     y IN group_carrier(FST(cohcarrier_ml_at r M H S k alg thetabar))
     ==> SND(cohcarrier_ml_at r M H S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar (poly_var r (INR d')))
          (SND(cohcarrier_ml_at r M H S k alg thetabar)
            (cohcarrier_ml_at_frac r M S k alg thetabar (poly_var r (INR d)))
            y) =
         SND(cohcarrier_ml_at r M H S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar
            (poly_var r (INR (ring_mul (integer_mod_ring M) d d')))) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (ring_module r))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:R ring) (cohcarrier_gens M S))
     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) (k:K ring) alg
        thetabar)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gens M S
        ==> module_homomorphism r
             (cohcarrier_h1 M H (ring_module (r:R ring)),
              cohcarrier_h1 M H (ring_module r))
             (cohcarrier_op_family M H (ring_module r) g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                   `FST(ring_module (r:R ring))`; `SND(ring_module (r:R
                     ring))`;
                   `g:num+int`] COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g' f. g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
             f IN group_carrier(FST(cohcarrier_h1 M H (ring_module (r:R
               ring))))
             ==> cohcarrier_op_family M H (ring_module r) g
                   (cohcarrier_op_family M H (ring_module r) g' f) =
                 cohcarrier_op_family M H (ring_module r) g'
                   (cohcarrier_op_family M H (ring_module r) g f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                   `FST(ring_module (r:R ring))`; `SND(ring_module (r:R
                     ring))`;
                   `g:num+int`; `g':num+int`; `f:int^2^2->R`]
      COHCARRIER_OP_FAMILY_COMM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `y IN group_carrier(FST(cohcarrier_ml_at (r:R ring) M H S (k:K ring) alg
                             thetabar))` THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_heckedata_ml;
              cohcarrier_heckedata_module; cohcarrier_ml_at_frac] THEN
  REWRITE_TAC[PAIR] THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (ring_module (r:R
    ring)))`;
                 `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
                 `cohcarrier_gens M S`;
                 `cohcarrier_op_family M H (ring_module (r:R ring))`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (ring_module (r:R
    ring)))`;
                 `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
                 `cohcarrier_gens M S`;
                 `cohcarrier_op_family M H (ring_module (r:R ring))`]
    MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  REWRITE_TAC[cohcarrier_heckedata_module; PAIR] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (cohcarrier_gens M S)`;
    `ring_carrier(poly_ring (r:R ring) (cohcarrier_gens M S)) DIFF
     cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) (k:K ring) alg
       thetabar`;
    `(FST(cohcarrier_h1 M H (ring_module (r:R ring))),
      cohcarrier_heckedata_op_alg_hom r (cohcarrier_h1 M H (ring_module r))
        (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r)))`]
   MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2->R`; `a:(num+int->num)->R`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M) d d' IN
    group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `d IN group_carrier(unit_group(integer_mod_ring M))` THEN
    UNDISCH_TAC `d' IN group_carrier(unit_group(integer_mod_ring M))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INR d IN cohcarrier_gens M S /\ INR d' IN cohcarrier_gens M S /\
    INR (ring_mul (integer_mod_ring M) d d') IN cohcarrier_gens M S`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                distinctness "sum"] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_op_family M H (ring_module (r:R ring)) (INR d) x IN
    group_carrier(FST(cohcarrier_h1 M H (ring_module r)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[ML_IAC_RA79_LOC_ACT_FRAC; POLY_VAR; RESTRICTION] THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`;
                 `d':int`; `d:int`; `x:int^2^2->R`] ML_IAC_RA79_DIAM_MUL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_SYM]);;

(* ra79_diam_triv: iaavoid.ml, class K. *)

let ML_IAC_RA79_DIAM_TRIV = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) d f.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     module r (V,e) /\ d IN H /\
     f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
     ==> cohcarrier_diamond M H d f = f`,
  (* FLT/twdiamond.ml *)
  ACCEPT_TAC COHCARRIER_DIAMOND_OF_MEM);;

(* ra79_ml_diam_triv: iaavoid.ml, class K. *)

let ML_IAC_RA79_ML_DIAM_TRIV = prove
 (`!(r:R ring) M (H:int->bool) S (k:K ring) (alg:R->K) thetabar u y.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     u IN H /\
     y IN group_carrier(FST(cohcarrier_ml_at r M H S k alg thetabar))
     ==> SND(cohcarrier_ml_at r M H S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar (poly_var r (INR u)))
          y = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (ring_module r))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:R ring) (cohcarrier_gens M S))
     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) (k:K ring) alg
        thetabar)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gens M S
        ==> module_homomorphism r
             (cohcarrier_h1 M H (ring_module (r:R ring)),
              cohcarrier_h1 M H (ring_module r))
             (cohcarrier_op_family M H (ring_module r) g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                   `FST(ring_module (r:R ring))`; `SND(ring_module (r:R
                     ring))`;
                   `g:num+int`] COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g' f. g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
             f IN group_carrier(FST(cohcarrier_h1 M H (ring_module (r:R
               ring))))
             ==> cohcarrier_op_family M H (ring_module r) g
                   (cohcarrier_op_family M H (ring_module r) g' f) =
                 cohcarrier_op_family M H (ring_module r) g'
                   (cohcarrier_op_family M H (ring_module r) g f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                   `FST(ring_module (r:R ring))`; `SND(ring_module (r:R
                     ring))`;
                   `g:num+int`; `g':num+int`; `f:int^2^2->R`]
      COHCARRIER_OP_FAMILY_COMM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `y IN group_carrier(FST(cohcarrier_ml_at (r:R ring) M H S (k:K ring) alg
                             thetabar))` THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_heckedata_ml;
              cohcarrier_heckedata_module; cohcarrier_ml_at_frac] THEN
  REWRITE_TAC[PAIR] THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (ring_module (r:R
    ring)))`;
                 `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
                 `cohcarrier_gens M S`;
                 `cohcarrier_op_family M H (ring_module (r:R ring))`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (ring_module (r:R
    ring)))`;
                 `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
                 `cohcarrier_gens M S`;
                 `cohcarrier_op_family M H (ring_module (r:R ring))`]
    MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  REWRITE_TAC[cohcarrier_heckedata_module; PAIR] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (cohcarrier_gens M S)`;
    `ring_carrier(poly_ring (r:R ring) (cohcarrier_gens M S)) DIFF
     cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) (k:K ring) alg
       thetabar`;
    `(FST(cohcarrier_h1 M H (ring_module (r:R ring))),
      cohcarrier_heckedata_op_alg_hom r (cohcarrier_h1 M H (ring_module r))
        (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r)))`]
   MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2->R`; `a:(num+int->num)->R`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `u IN group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `INR u IN cohcarrier_gens M S` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                distinctness "sum"] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ML_IAC_RA79_LOC_ACT_FRAC; POLY_VAR; RESTRICTION] THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`;
                 `u:int`; `x:int^2^2->R`] ML_IAC_RA79_DIAM_TRIV) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

(* ra80_coef_select: iaavoid.ml, class V. *)

let ML_IAC_RA80_COEF_SELECT = prove
 (`!(G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (s:K->bool) (w:K->B).
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL s c /\ (!z. z IN s ==> c z IN ring_carrier r)
            /\
                   x = group_sum G s (\z. e (sc (c z)) (w z)))
     ==> ?CO. (!x. x IN group_carrier G
                   ==> EXTENSIONAL s (CO x) /\
                       (!z. z IN s ==> CO x z IN ring_carrier r) /\
                       group_sum G s (\z. e (sc (CO x z)) (w z)) = x) /\
              (!x c. x IN group_carrier G /\ EXTENSIONAL s c /\
                     (!z. z IN s ==> c z IN ring_carrier r) /\
                     group_sum G s (\z. e (sc (c z)) (w z)) = x
                     ==> CO x = c)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\x:B. @cc:K->R. EXTENSIONAL s cc /\
                    (!z. z IN s ==> cc z IN ring_carrier r) /\
                    x = group_sum G s (\z. (e:S->B->B) ((sc:R->S) (cc z)) (w
                      z))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:B`)
     THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT1) THEN SMT_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT2 th) THEN CONJ_TAC THENL
     [ACCEPT_TAC(SELECT_RULE(CONJUNCT1 th)); ALL_TAC]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ra80_sum_smul: iaavoid.ml, class V. *)

let ML_IAC_RA80_SUM_SMUL = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (s:K->bool)
    (w:K->B) c a.
     module A (G,e) /\ ring_homomorphism (r,A) sc /\ FINITE s /\
     a IN ring_carrier A /\
     (!z. z IN s ==> w z IN group_carrier G /\ c z IN ring_carrier r)
     ==> e a (group_sum G s (\z. e (sc (c z)) (w z))) =
         group_sum G s (\z. e (sc (c z)) (e a (w z)))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_SMUL_ID; MODULE_SMUL_INV;
    MODULE_SMUL_SMUL_SYM; MODULE_IMP_ABELIAN_GROUP] THEN
  SUBGOAL_THEN `!z. z IN s ==> (sc:R->S) (c (z:K)) IN ring_carrier A`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:R ring,A:S ring) (sc:R->S)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:S->B->B) a`; `s:K->bool`;
                 `\z. (e:S->B->B) ((sc:R->S) (c z)) ((w:K->B) z)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ra99_rep_perm_g: iaavoid.ml, class V. *)

let ML_IAC_RA99_REP_PERM_G = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (D0:I->bool)
    (b:J->bool) (w:I#J->B) a (sg:I->I) (ti:I->I) (c:I#J->R).
     module A (G,e) /\ ring_homomorphism (r,A) sc /\ FINITE D0 /\ FINITE b /\
     a IN ring_carrier A /\
     (!z. z IN D0 CROSS b ==> w z IN group_carrier G /\ c z IN ring_carrier r)
       /\
     (!d0. d0 IN D0
           ==> sg d0 IN D0 /\ ti d0 IN D0 /\ sg (ti d0) = d0 /\ ti (sg d0) =
             d0) /\
     (!d0 y. d0 IN D0 /\ y IN b ==> e a (w(d0,y)) = w(sg d0,y))
     ==> e a (group_sum G (D0 CROSS b) (\z. e (sc (c z)) (w z))) =
         group_sum G (D0 CROSS b) (\z. e (sc (c (ti (FST z),SND z))) (w z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
                 `(D0:I->bool) CROSS (b:J->bool)`; `w:I#J->B`;
                 `c:I#J->R`; `a:S`] ML_IAC_RA80_SUM_SMUL) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\z:I#J. ((sg:I->I) (FST z),SND z)) (D0 CROSS b) =
    (D0:I->bool) CROSS (b:J->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (G:B group)
     (IMAGE (\z:I#J. ((sg:I->I) (FST z),SND z)) (D0 CROSS b))
     (\z. (e:S->B->B) ((sc:R->S) (c ((ti:I->I) (FST z),SND z)))
            ((w:I#J->B) z))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `\z:I#J. ((sg:I->I) (FST z),SND z)`;
                 `\z. (e:S->B->B) ((sc:R->S) (c ((ti:I->I) (FST z),SND z)))
                        ((w:I#J->B) z)`;
                 `(D0:I->bool) CROSS (b:J->bool)`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_DEF] THEN ASM_SIMP_TAC[]);;

(* ra80_sum_add: iaavoid.ml, class V. *)

let ML_IAC_RA80_SUM_ADD = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (s:K->bool)
    (w:K->B) c c'.
     module A (G,e) /\ ring_homomorphism (r,A) sc /\ FINITE s /\
     (!z. z IN s ==> w z IN group_carrier G /\ c z IN ring_carrier r /\
                     c' z IN ring_carrier r)
     ==> group_mul G (group_sum G s (\z. e (sc (c z)) (w z)))
                     (group_sum G s (\z. e (sc (c' z)) (w z))) =
         group_sum G s (\z. e (sc (ring_add r (c z) (c' z))) (w z))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_IMP_ABELIAN_GROUP] THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> (sc:R->S) (c z) IN ring_carrier A /\
            sc (c' z) IN ring_carrier A /\
            sc (ring_add (r:R ring) (c (z:K)) (c' z)) =
            ring_add A (sc (c z)) (sc (c' z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_homomorphism (r:R ring,A:S ring) (sc:R->S)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC
      THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `group_sum (G:B group) (s:K->bool)
     (\z. group_mul G ((e:S->B->B) ((sc:R->S) (c z)) (w z))
                      (e (sc (c' z)) (w z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]]);;

(* ra99_aug_fun: iaavoid.ml, class V. *)

let ML_IAC_RA99_AUG_FUN = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (dm:K->S)
    (D0:I->bool) (b:J->bool) (w:I#J->B) (D:K->bool) b1.
     module A (G,e) /\ ring_homomorphism (r,A) sc /\
     FINITE D0 /\ FINITE b /\ b1 IN b /\
     (!z. z IN D0 CROSS b ==> w z IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (D0 CROSS b) c /\
                   (!z. z IN D0 CROSS b ==> c z IN ring_carrier r) /\
                   x = group_sum G (D0 CROSS b) (\z. e (sc (c z)) (w z))) /\
     (!d. d IN D
          ==> dm d IN ring_carrier A /\
              ?sg. (!d0. d0 IN D0 ==> sg d0 IN D0) /\
                   (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                             ==> d0 = d0') /\
                   (!d0 y. d0 IN D0 /\ y IN b
                           ==> e (dm d) (w(d0,y)) = w(sg d0,y)))
     ==> ?fl. (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
              (!x y. x IN group_carrier G /\ y IN group_carrier G
                     ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
              (!d x. d IN D /\ x IN group_carrier G ==> fl(e (dm d) x) = fl
                x) /\
              (!c x. c IN ring_carrier r /\ x IN group_carrier G
                     ==> fl(e (sc c) x) = ring_mul r (fl x) c) /\
              (!d0 y. d0 IN D0 /\ y IN b
                      ==> fl(w(d0,y)) = if y = b1 then ring_1 r else ring_0
                        r)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_1_SMUL; MODULE_0_SMUL] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (sc:R->S) c IN ring_carrier A) /\
    sc (ring_0 r) = ring_0 A /\ sc (ring_1 r) = ring_1 A`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:R ring,A:S ring) (sc:R->S)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
                 `(D0:I->bool) CROSS (b:J->bool)`; `w:I#J->B`]
    ML_IAC_RA80_COEF_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CO:B->I#J->R` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\x:B. ring_sum (r:R ring) (D0:I->bool)
            (\d0. (CO:B->I#J->R) x (d0,(b1:J)))` THEN
  BETA_TAC THEN REWRITE_TAC[RING_SUM] THEN
  REPEAT CONJ_TAC THENL
   [
   MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(CO:B->I#J->R) (group_mul G x y) =
      RESTRICTION ((D0:I->bool) CROSS (b:J->bool))
       (\z. ring_add (r:R ring) (CO x z) (CO y z))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION; RING_ADD] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (G:B group) ((D0:I->bool) CROSS (b:J->bool))
         (\z. (e:S->B->B) ((sc:R->S)
                (ring_add (r:R ring) ((CO:B->I#J->R) x z) (CO y z)))
              ((w:I#J->B) z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                     `sc:R->S`; `(D0:I->bool) CROSS (b:J->bool)`;
                     `w:I#J->B`; `(CO:B->I#J->R) x`; `(CO:B->I#J->R) y`]
        ML_IAC_RA80_SUM_ADD) THEN
      ASM_SIMP_TAC[FINITE_CROSS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:I->bool)
       (\d0. ring_add r ((CO:B->I#J->R) x (d0,(b1:J))) (CO y (d0,b1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[IN_CROSS]];
   MAP_EVERY X_GEN_TAC [`d:K`; `x:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(d:K) IN D`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `sg:I->I` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`D0:I->bool`; `sg:I->I`] SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `ti:I->I`) THEN
    SUBGOAL_THEN `!d0. d0 IN D0 ==> (ti:I->I) (sg d0) = d0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
      `sc:R->S`;
                   `D0:I->bool`; `b:J->bool`; `w:I#J->B`; `(dm:K->S) d`;
                   `sg:I->I`; `ti:I->I`; `(CO:B->I#J->R) x`]
      ML_IAC_RA99_REP_PERM_G) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `(CO:B->I#J->R) ((e:S->B->B) ((dm:K->S) d) x) =
      RESTRICTION ((D0:I->bool) CROSS (b:J->bool))
       (\z. CO x ((ti:I->I) (FST z),SND z))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   IN_CROSS; FORALL_PAIR_THM] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:I->bool)
       (\d0. (CO:B->I#J->R) x ((ti:I->I) d0,(b1:J)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (IMAGE (sg:I->I) D0)
       (\d0. (CO:B->I#J->R) x ((ti:I->I) d0,(b1:J)))` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_DEF];
   MAP_EVERY X_GEN_TAC [`c:R`; `x:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_homomorphism (r,A) (sc:R->S)` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism] th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`] MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(CO:B->I#J->R) ((e:S->B->B) ((sc:R->S) c) x) =
      RESTRICTION ((D0:I->bool) CROSS (b:J->bool))
       (\z. ring_mul (r:R ring) (CO x z) c)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
        RING_MUL] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (G:B group) ((D0:I->bool) CROSS (b:J->bool))
         (\z. (e:S->B->B) ((sc:R->S) ((CO:B->I#J->R) x z))
               (e (sc c) ((w:I#J->B) z)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]
         THEN
        MAP_EVERY X_GEN_TAC [`d0:I`; `y:J`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(CO:B->I#J->R) x (d0,y) IN ring_carrier r /\
                      (w:I#J->B)(d0,y) IN group_carrier G` STRIP_ASSUME_TAC
                        THENL
         [ASM_SMT_TAC[IN_CROSS]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION; IN_CROSS] THEN
        UNDISCH_TAC `ring_homomorphism (r,A) (sc:R->S)` THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
        ALL_TAC] THEN
      MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
        `sc:R->S`;
                     `(D0:I->bool) CROSS (b:J->bool)`; `w:I#J->B`;
                     `(CO:B->I#J->R) x`; `(sc:R->S) c`] ML_IAC_RA80_SUM_SMUL)
                       THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_CROSS] THEN ASM_MESON_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:I->bool)
       (\d0. ring_mul r ((CO:B->I#J->R) x (d0,(b1:J))) c)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS];
      MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SMT_TAC[IN_CROSS]];
   MAP_EVERY X_GEN_TAC [`d0:I`; `y:J`] THEN STRIP_TAC THEN
   SUBGOAL_THEN
     `(CO:B->I#J->R) ((w:I#J->B)(d0,y)) =
      RESTRICTION ((D0:I->bool) CROSS (b:J->bool))
       (\z. if z = (d0,y) then ring_1 (r:R ring) else ring_0 r)`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_CROSS];
        REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0;
          RING_1];
        TRANS_TAC EQ_TRANS
         `group_sum (G:B group) ((D0:I->bool) CROSS (b:J->bool))
           (\z. if z = ((d0:I),(y:J)) then (w:I#J->B) z else group_id G)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:I#J` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[IN_CROSS];
          MATCH_MP_TAC GROUP_SUM_EQ_DELTA THEN ASM_SIMP_TAC[IN_CROSS]]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:I->bool)
       (\d. if d = d0 then (if (y:J) = b1 then ring_1 r else ring_0 r) else
         ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:I` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_CROSS; PAIR_EQ] THEN
      REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[RING_SUM_DELTA_GEN] THEN REPEAT COND_CASES_TAC THEN
      ASM_SMT_TAC[RING_0; RING_1]]]);;

(* ra99_box_sh: iaavoid.ml, class V. *)

let ML_IAC_RA99_BOX_SH = prove
 (`!(Rinf:C ring) (G:X group) (e':C->X->X) (t:num->C) (tb:(num->num)->C) rr p
    (e:num->num) (E:(num->num)->bool).
     module Rinf (G,e') /\
     (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb IN ring_carrier Rinf) /\
     (!bb x. x < rr
             ==> tb (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)}
     ==> !i. i < rr
             ==> (!be. be IN E ==> (\k. if k = i then (if be i + 1 < p EXP e
               i then be i + 1 else 0) else be k) IN E) /\
                 (!be bf. be IN E /\ bf IN E /\ (\k. if k = i then (if be i +
                   1 < p EXP e i then be i + 1 else 0) else be k) = (\k. if k
                     = i then (if bf i + 1 < p EXP e i then bf i + 1 else 0)
                       else bf k) ==> be = bf) /\
                 (!be y. be IN E /\ y IN group_carrier G
                         ==> e' (t i) (e' (tb be) y) = e' (tb (\k. if k = i
                           then (if be i + 1 < p EXP e i then be i + 1 else
                             0) else be k)) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
  [X_GEN_TAC `be:num->num` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC
    THEN
   CONJ_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN REPEAT COND_CASES_TAC
     THEN
   ASM_SMT_TAC[LE_0; LET_TRANS];
   MAP_EVERY X_GEN_TAC [`be:num->num`; `bf:num->num`] THEN
   ASM_REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN STRIP_TAC THEN X_GEN_TAC
     `k:num` THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
   ASM_CASES_TAC `k:num = i` THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
   FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
   SUBGOAL_THEN `(be:num->num) i < p EXP e i /\ (bf:num->num) i < p EXP e i`
   MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
   ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`be:num->num`; `y:X`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`] MODULE_MUL_SMUL)
    THEN
  MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(t:num->C) i IN ring_carrier Rinf` ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (tb:(num->num)->C) (\k. if k = i then m else be k) =
                    ring_mul Rinf (ring_pow Rinf (t i) m)
                     (tb (\k. if k = i then 0 else be k))`
  ASSUME_TAC THENL
  [INDUCT_TAC THENL [ASM_SIMP_TAC[ring_pow; RING_MUL_LID]; ALL_TAC] THEN
   SUBGOAL_THEN `(\k. if k = i then SUC m else (be:num->num) k) =
                 (\i'. if i' = i then (\k. if k = i then m else be k) i' + 1
                       else (\k. if k = i then m else be k) i')` SUBST1_TAC
                         THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC
     THEN
    REWRITE_TAC[ADD1];
    ALL_TAC] THEN
   ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[ring_pow; RING_MUL_ASSOC; RING_POW];
   ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(be:num->num) i`) THEN
  SUBGOAL_THEN `(\k:num. if k = i then be i else (be:num->num) k) = be`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `(be:num->num) i < p EXP e i` ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(be:num->num) i + 1 < p EXP e i` THENL
  [REWRITE_TAC[ASSUME `(be:num->num) i + 1 < p EXP e i`] THEN
   SUBGOAL_THEN `(\k:num. if k = i then be i + 1 else (be:num->num) k) =
                 (\k. if k = i then be k + 1 else be k)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
     ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   FIRST_ASSUM(MP_TAC o SPECL [`be:num->num`; `i:num`] o
     check (is_forall o concl)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
   CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~((be:num->num) i + 1 < p EXP e i)`] THEN
  TRANS_TAC EQ_TRANS `(e':C->X->X) (ring_mul Rinf ((t:num->C) i)
    ((tb:(num->num)->C) be)) y` THEN
  CONJ_TAC THENL
  [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul Rinf (t i) (tb be) =
    ring_mul Rinf (ring_pow Rinf ((t:num->C) i) (p EXP e i))
       ((tb:(num->num)->C) (\k. if k = i then 0 else (be:num->num) k))`
  SUBST1_TAC THENL
  [SUBGOAL_THEN `p EXP e i = SUC((be:num->num) i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
   ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(e':C->X->X) (ring_pow Rinf ((t:num->C) i) (p EXP e i))
    (e' ((tb:(num->num)->C) (\k. if k = i then 0 else (be:num->num) k)) y)`
      THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RING_POW]);;

(* ra99_indep: iaavoid.ml, class V. *)

let ML_IAC_RA99_INDEP = prove
 (`!(r:R ring) (Rinf:C ring) (G:X group) (e':C->X->X) (iota:R->C) (t:num->C)
    (tb:(num->num)->C) rr p (e:num->num) (E:(num->num)->bool) (v:num->X) nn.
     module Rinf (G,e') /\ ring_homomorphism (r,Rinf) iota /\
     (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
     (!bb x. x < rr
             ==> tb (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)} /\
     FINITE E /\ ~(p = 0) /\
     (!j. j < nn ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                   (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier
                     r) /\
                   x = group_sum G (E CROSS {j:num | j < nn})
                        (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z)))))
     ==> !c j0. (!j. j < nn ==> c j IN ring_carrier r) /\ j0 < nn /\
                group_sum G {j:num | j < nn} (\j. e' (iota (c j)) (v j)) IN
                group_carrier(subgroup_generated G
                  {y | ?i x. i < rr /\ x IN group_carrier G /\
                             y = group_mul G (e' (t i) x) (group_inv G x)})
                ==> c j0 = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\i:num. 0:num) IN (E:(num->num)->bool)` (LABEL_TAC "z0")
    THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[LT_NZ; EXP_EQ_0]; ALL_TAC]
     THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (iota:R->C) c IN ring_carrier
    Rinf`
   (LABEL_TAC "io") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
     THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `r:R ring`;
    `iota:R->C`;
    `t:num->C`; `E:(num->num)->bool`; `{j:num | j < nn}`;
    `\z:(num->num)#num. (e':C->X->X) (tb (FST z)) (v (SND z))`; `{i:num | i <
      rr}`;
    `j0:num`] ML_IAC_RA99_AUG_FUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[FINITE_NUMSEG_LT];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN REPEAT
        STRIP_TAC THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `t:num->C`;
        `tb:(num->num)->C`; `rr:num`; `p:num`; `e:num->num`;
          `E:(num->num)->bool`]
        ML_IAC_RA99_BOX_SH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> MP_TAC(MP (SPEC `d:num` th) (ASSUME `(d:num) <
        rr`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1")
        (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3"))) THEN
      EXISTS_TAC `\be:num->num. (\k. if k = d then (if be d + 1 < p EXP e d
                    then be d + 1 else 0) else be k)` THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [USE_THEN "b1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "b2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM
          ACCEPT_TAC;
        USE_THEN "b3" MATCH_MP_TAC THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  UNDISCH_THEN `E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)}` (K ALL_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND; IN_ELIM_THM]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `fl:X->R` (CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "del")))))) THEN
  SUBGOAL_THEN `(fl:X->R) (group_id G) = ring_0 r` (LABEL_TAC "id") THENL
   [USE_THEN "add" (MP_TAC o SPECL [`group_id G:X`; `group_id G:X`]) THEN
    REWRITE_TAC[GROUP_ID; MATCH_MP GROUP_MUL_LID (ISPEC `G:X group`
      GROUP_ID)] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    USE_THEN "car" (MP_TAC o SPEC `group_id G:X`) THEN REWRITE_TAC[GROUP_ID]
      THEN
    MESON_TAC[RING_RULE `!r t:A. t IN ring_carrier r
                           ==> (ring_add r t t = t <=> t = ring_0 r)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. j < nn ==> (fl:X->R) ((v:num->X) j) = if j = j0 then
    ring_1 r else ring_0 r`
   (LABEL_TAC "v0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "del" (MP_TAC o SPECL [`\i:num. 0:num`; `j:num`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e':C->X->X) (ring_1 Rinf) ((v:num->X) j) = v j`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G
                    ==> ring_add r ((fl:X->R) x) (fl(group_inv G x)) = ring_0
                      r`
   (LABEL_TAC "linv") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(fl:X->R) (group_mul G x (group_inv G x))` THEN
      CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "add" MATCH_MP_TAC THEN
       ASM_SIMP_TAC[GROUP_INV];
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_MUL_RINV th]) THEN
      USE_THEN "id" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G
                  {y | ?i x. (i:num) < rr /\ x IN group_carrier G /\
                             y = group_mul G ((e':C->X->X) ((t:num->C) i) x)
                                   (group_inv G x)})
                SUBSET {x | x IN group_carrier G /\ (fl:X->R) x = ring_0 r}`
   (LABEL_TAC "ker") THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:X` THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `x:X`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      SUBGOAL_THEN `(e':C->X->X) (t (i:num)) x IN group_carrier G` ASSUME_TAC
        THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      TRY(ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_ADD_LZERO;
        RING_0]) THEN
      TRY(REMOVE_THEN "linv" (MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[RING_ADD_LZERO; GROUP_INV])];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= nn
                    ==> (fl:X->R) (group_sum G {j:num | j < n}
                          (\j. (e':C->X->X) (iota ((c:num->R) j)) (v j))) =
                        if j0 < n then c j0 else ring_0 r`
   (LABEL_TAC "sum") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1(SPEC_ALL
       GROUP_SUM_CLAUSES_EXISTS); LT] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(n:num) < nn /\ n <= nn` STRIP_ASSUME_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(n:num) <= nn`)) THEN
    DISCH_TAC THEN REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    MP_TAC(ISPECL [`G:X group`; `n:num`; `{j:num | j < n}`;
      `\j:num. (e':C->X->X) (iota ((c:num->R) j)) (v j)`]
        ABELIAN_GROUP_SUM_CLAUSES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(e':C->X->X) (iota ((c:num->R) n)) (v n) IN group_carrier G`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
       ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[IN_ELIM_THM;
      LT_REFL; LT] THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN
    ASM_CASES_TAC `j0:num = n` THEN ASM_REWRITE_TAC[LT_REFL] THENL
     [ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO; RING_MUL; RING_1];
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO;
        RING_0]];
    ALL_TAC] THEN
  REMOVE_THEN "sum" (MP_TAC o SPEC `nn:num`) THEN ASM_REWRITE_TAC[LE_REFL]
    THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "ker" (MP_TAC o SPEC `group_sum G {j:num | j < nn}
     (\j. (e':C->X->X) (iota ((c:num->R) j)) (v j))` o REWRITE_RULE[SUBSET])
       THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* ra99_gen: iaavoid.ml, class V. *)

let ML_IAC_RA99_GEN = prove
 (`!(r:R ring) (Rinf:C ring) (G:X group) (e':C->X->X) (iota:R->C) (t:num->C)
    (tb:(num->num)->C) rr p (e:num->num) (E:(num->num)->bool) (v:num->X) nn.
     module Rinf (G,e') /\ ring_homomorphism (r,Rinf) iota /\
     (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
     (!bb x. x < rr
             ==> tb (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)} /\
     FINITE E /\ ~(p = 0) /\
     (!j. j < nn ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                   (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier
                     r) /\
                   x = group_sum G (E CROSS {j:num | j < nn})
                        (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z)))))
     ==> !x. x IN group_carrier G
             ==> ?c. (!j. j < nn ==> c j IN ring_carrier r) /\
                     group_mul G x (group_inv G (group_sum G {j:num | j < nn}
                        (\j. e' (iota (c j)) (v j)))) IN
                     group_carrier(subgroup_generated G
                       {y | ?i x. i < rr /\ x IN group_carrier G /\
                                  y = group_mul G (e' (t i) x) (group_inv G
                                    x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `KK = group_carrier(subgroup_generated G
                       {y | ?i x. (i:num) < rr /\ x IN group_carrier G /\
                          y = group_mul G ((e':C->X->X) ((t:num->C) i) x)
                                (group_inv G x)})` THEN
  SUBGOAL_THEN `(KK:X->bool) subgroup_of G` (LABEL_TAC "ks") THENL
   [EXPAND_TAC "KK" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  USE_THEN "ks" (fun th -> let ths = CONJUNCTS (REWRITE_RULE[subgroup_of] th)
    in
    LABEL_TAC "ksub" (el 0 ths) THEN LABEL_TAC "kid" (el 1 ths) THEN
    LABEL_TAC "kinv" (el 2 ths) THEN LABEL_TAC "kmul" (el 3 ths)) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (iota:R->C) c IN ring_carrier
    Rinf`
   (LABEL_TAC "io") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
     THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i x. (i:num) < rr /\ x IN group_carrier G
                      ==> group_mul G ((e':C->X->X) ((t:num->C) i) x)
                        (group_inv G x) IN KK`
   (LABEL_TAC "kg") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "KK" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `x:X`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= rr
                    ==> !bb y. (!i. ~(i < k) ==> (bb:num->num) i = 0) /\
                               y IN group_carrier G
                               ==> group_mul G ((e':C->X->X) (tb bb) y)
                                     (group_inv G y) IN KK`
   (LABEL_TAC "tbk0") THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `bb = (\i:num. 0:num)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN ASM_SMT_TAC[LT];
         ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e':C->X->X) (ring_1 Rinf) y = y` SUBST1_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
         ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_MUL_RINV th]) THEN
      USE_THEN "kid" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "ihk")] THEN
    SUBGOAL_THEN `(k:num) < rr` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!m bb y. (!i. ~(i < SUC k) ==> (bb:num->num) i = 0) /\ bb k
      = m /\
                           y IN group_carrier G
                           ==> group_mul G ((e':C->X->X) (tb bb) y)
                                 (group_inv G y) IN KK`
     (LABEL_TAC "inner") THENL
     [INDUCT_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "ihk" MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i:num = k` THENL
         [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
        ALL_TAC] THEN
      POP_ASSUM(LABEL_TAC "ihm") THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(tb:(num->num)->C) bb =
                    ring_mul Rinf (t (k:num)) (tb (\i. if i = k then m else
                      bb i))`
       ASSUME_TAC THENL
       [MP_TAC(SPECL [`\i:num. if i = k then m else (bb:num->num) i`; `k:num`]
         (ASSUME `!bb x. x < rr
             ==> (tb:(num->num)->C) (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)`)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
        BETA_TAC THEN ASM_CASES_TAC `i:num = k` THEN ASM_REWRITE_TAC[] THEN
          ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(e':C->X->X) (tb (\i. if i = k then m else (bb:num->num)
        i)) y
                    IN group_carrier G` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
         ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(e':C->X->X) (tb (bb:num->num)) y =
                    e' (t (k:num)) (e' (tb (\i. if i = k then m else bb i))
                      y)`
       SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
         MODULE_MUL_SMUL) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(e':C->X->X) (t (k:num)) (e' (tb (\i. if i = k then m else
                    (bb:num->num) i)) y) IN group_carrier G` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `!a b. a = b /\ b IN (KK:X->bool) ==> a IN KK`) THEN
      EXISTS_TAC `group_mul G
         (group_mul G ((e':C->X->X) (t (k:num)) (e' (tb (\i. if i = k then m
           else
            (bb:num->num) i)) y))
            (group_inv G (e' (tb (\i. if i = k then m else bb i)) y)))
         (group_mul G (e' (tb (\i. if i = k then m else bb i)) y) (group_inv
           G y))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
         AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
          GROUP_MUL_LID];
        USE_THEN "kmul" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "kg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "ihm" MATCH_MP_TAC THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV)
            THEN
          ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          ASM_CASES_TAC `i:num = k` THENL
           [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC
             THEN
            FIRST_ASSUM ACCEPT_TAC]]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "inner" MATCH_MP_TAC THEN
    EXISTS_TAC `(bb:num->num) k` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!be y. be IN (E:(num->num)->bool) /\ y IN group_carrier G
                       ==> group_mul G ((e':C->X->X) ((tb:(num->num)->C) be)
                         y)
                             (group_inv G y) IN KK`
   (LABEL_TAC "tbK") THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "tbk0" (MP_TAC o SPEC `rr:num`) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
      THEN
    UNDISCH_TAC `(be:num->num) IN E` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `HH = {x | x IN group_carrier G /\
     ?c. (!j. j < nn ==> (c:num->R) j IN ring_carrier r) /\
         group_mul G x (group_inv G (group_sum G {j:num | j < nn} (\j.
           (e':C->X->X) (iota ((c:num->R) j)) (v j)))) IN KK}` THEN
  SUBGOAL_THEN `!f. (!j. j < nn ==> (f:num->R) j = ring_0 r)
                    ==> group_sum G {j:num | j < nn} (\j. (e':C->X->X) (iota
                      ((f:num->R) j)) (v j)) = group_id G` (LABEL_TAC "sz")
                        THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `group_sum G {j:num | j < nn} (\j. group_id (G:X
      group))` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]] THEN MATCH_MP_TAC
      GROUP_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_0_SMUL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(HH:X->bool) subgroup_of G` (LABEL_TAC "hs") THENL
   [EXPAND_TAC "HH" THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `\j:num. ring_0 (r:R ring)` THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[RING_0] THEN
      USE_THEN "sz" (MP_TAC o SPEC `\j:num. ring_0 (r:R ring)`) THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GROUP_INV_ID; MATCH_MP GROUP_MUL_LID (ISPEC `G:X group`
        GROUP_ID)] THEN
      USE_THEN "kid" ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:num->R`
        STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `\j:num. ring_neg r ((c:num->R)
        j)` THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[RING_NEG] THEN
      SUBGOAL_THEN `group_sum G {j:num | j < nn} (\j. (e':C->X->X) (iota
        (ring_neg r ((c:num->R) j))) (v j)) = group_inv G (group_sum G {j:num
          | j < nn} (\j. (e':C->X->X) (iota ((c:num->R) j)) (v j)))`
            SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_SUM] THEN
        MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `r:R ring`;
          `iota:R->C`; `{j:num | j < nn}`; `v:num->X`;
          `\j:num. ring_neg r ((c:num->R) j)`; `c:num->R`] ML_IAC_RA80_SUM_ADD)
            THEN
        CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
          RING_NEG]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "sz" (MP_TAC o SPEC
          `\j:num. ring_add r (ring_neg r ((c:num->R) j)) (c j)`) THEN
        CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD_LNEG]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G (group_inv G x) (group_inv G (group_inv G
        (group_sum G {j:num | j < nn} (\j. (e':C->X->X) (iota ((c:num->R) j))
          (v j))))) =
                    group_inv G (group_mul G x (group_inv G (group_sum G
                      {j:num | j < nn} (\j. (e':C->X->X) (iota ((c:num->R)
                        j)) (v j)))))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_SUM] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
        REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_SUM];
        USE_THEN "kinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:num->R` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:num->R`
        STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    EXISTS_TAC `\j:num. ring_add r ((c:num->R) j) (d j)` THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[RING_ADD] THEN
    MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `r:R ring`;
      `iota:R->C`; `{j:num | j < nn}`; `v:num->X`; `c:num->R`; `d:num->R`]
      ML_IAC_RA80_SUM_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[]
       `!a b. a = b /\ b IN (KK:X->bool) ==> a IN KK`) THEN
    EXISTS_TAC `group_mul G (group_mul G x (group_inv G (group_sum G {j:num |
      j < nn} (\j. (e':C->X->X) (iota ((c:num->R) j)) (v j)))))
                  (group_mul G y (group_inv G (group_sum G {j:num | j < nn}
                    (\j. (e':C->X->X) (iota ((d:num->R) j)) (v j)))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_SUM; GROUP_MUL] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[ABELIAN_GROUP_MUL_AC] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_SUM; GROUP_MUL];
      USE_THEN "kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a be j. (a:R) IN ring_carrier r /\ (be:num->num) IN E /\
    (j:num) < nn
                         ==> (e':C->X->X) ((iota:R->C) a)
                               (e' ((tb:(num->num)->C) be) ((v:num->X) j)) IN
                                 HH`
   (LABEL_TAC "hb") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e':C->X->X) ((iota:R->C) a) ((v:num->X) (j:num)) IN
      group_carrier G /\
                  e' ((tb:(num->num)->C) be) (v j) IN group_carrier G`
                    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e':C->X->X) ((iota:R->C) a) (e' ((tb:(num->num)->C) be)
      ((v:num->X) (j:num))) =
                  e' (tb be) (e' (iota a) (v j))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)])
       THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "HH" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\k:num. if k = j then (a:R) else ring_0 r` THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `group_sum G {k:num | k < nn}
        (\k. (e':C->X->X) (iota (if k = j then (a:R) else ring_0 r)) (v k)) =
        e' (iota a) (v j)` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `group_sum G {k:num | k < nn}
        (\k. if k = j then (e':C->X->X) (iota (a:R)) (v j) else group_id G)`
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `k:num = j` THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])
          THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_0_SMUL) THEN
          ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tbK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  UNDISCH_TAC `(x:X) IN group_carrier G` THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->num)#num->R` STRIP_ASSUME_TAC o
    CONJUNCT1) THEN
  SUBGOAL_THEN `(x:X) IN HH` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
     [USE_THEN "hs" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`be:num->num`; `j:num`] THEN STRIP_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
    USE_THEN "hb" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM];
    EXPAND_TAC "HH" THEN REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[]]);;

(* ra99_dim: iaavoid.ml, class V. *)

let ML_IAC_RA99_DIM = prove
 (`!(r:R ring) (Rinf:C ring) (G:X group) (e':C->X->X) (iota:R->C) (t:num->C)
    (tb:(num->num)->C) rr p (e:num->num) (E:(num->num)->bool) (v:num->X) nn
    (Z:Y group) (ez:R->Y->Y) (fq:X->Y).
     module Rinf (G,e') /\ ring_homomorphism (r,Rinf) iota /\
     (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
     (!bb x. x < rr
             ==> tb (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)} /\
     FINITE E /\ ~(p = 0) /\
     (!j. j < nn ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                   (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier
                     r) /\
                   x = group_sum G (E CROSS {j:num | j < nn})
                        (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z)))))
     ==> ~(ring_1 r = ring_0 r) /\ module r (Z,ez) /\ group_homomorphism
       (G,Z) fq /\
         (!c x. c IN ring_carrier r /\ x IN group_carrier G
                ==> fq (e' (iota c) x) = ez c (fq x)) /\
         (!z. z IN group_carrier Z ==> ?x. x IN group_carrier G /\ fq x = z)
           /\
         (!i x. i < rr /\ x IN group_carrier G ==> fq (e' (t i) x) = fq x) /\
         (!x. x IN group_carrier G /\ fq x = group_id Z
              ==> x IN group_carrier(subgroup_generated G
                    {y | ?i x. i < rr /\ x IN group_carrier G /\
                               y = group_mul G (e' (t i) x) (group_inv G x)}))
         ==> module_dimension r (Z,ez) = nn`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ha") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC
    "zm")
    (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "lin")
    (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2 (LABEL_TAC "tinv")
     (LABEL_TAC "kk"))))))) THEN
  USE_THEN "ha" (LABEL_TAC "ind" o MATCH_MP ML_IAC_RA99_INDEP) THEN
  USE_THEN "ha" (LABEL_TAC "gen" o MATCH_MP ML_IAC_RA99_GEN) THEN
  USE_THEN "ha" (LABEL_TAC "gm" o el 0 o CONJUNCTS) THEN
  USE_THEN "ha" (LABEL_TAC "rh" o el 1 o CONJUNCTS) THEN
  USE_THEN "ha" (LABEL_TAC "tc" o el 2 o CONJUNCTS) THEN
  USE_THEN "ha" (LABEL_TAC "vc" o el 10 o CONJUNCTS) THEN
  REMOVE_THEN "ha" (K ALL_TAC) THEN
  SUBGOAL_THEN `abelian_group (G:X group) /\ abelian_group (Z:Y group)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc") (CONJUNCTS_THEN2 (LABEL_TAC
    "p1")
    (CONJUNCTS_THEN2 (LABEL_TAC "pinv") (LABEL_TAC "pmul")))) THEN
  SUBGOAL_THEN `!c x. c IN ring_carrier r /\ x IN group_carrier G
                ==> (e':C->X->X) ((iota:R->C) c) x IN group_carrier G`
   (LABEL_TAC "sc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL)
     THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rh" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n (f:num->X). (!j. j < n ==> f j IN group_carrier G)
                ==> (fq:X->Y) (group_sum G {j:num | j < n} f) =
                    group_sum Z {j:num | j < n} (\j. fq (f j))`
   (LABEL_TAC "psum") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1(SPEC_ALL
       GROUP_SUM_CLAUSES_EXISTS)] THEN
      USE_THEN "p1" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `f:num->X` THEN DISCH_TAC THEN REWRITE_TAC[NUMSEG_CLAUSES_LT]
      THEN
    SUBGOAL_THEN `(f:num->X) n IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(fq:X->Y) (f (n:num)) IN group_carrier Z` ASSUME_TAC THENL
     [USE_THEN "pc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:X group`; `n:num`; `{j:num | j < n}`; `f:num->X`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    MP_TAC(ISPECL [`Z:Y group`; `n:num`; `{j:num | j < n}`;
      `\j:num. (fq:X->Y) (f j)`] ABELIAN_GROUP_SUM_CLAUSES) THEN
    BETA_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{j:num | j < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{j:num | j < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
    USE_THEN "pmul" (fun th -> SIMP_TAC[th; GROUP_SUM;
      ASSUME `(f:num->X) n IN group_carrier G`]) THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. (!j. j < nn ==> (c:num->R) j IN ring_carrier r)
                ==> (fq:X->Y) (group_sum G {j:num | j < nn}
                      (\j. (e':C->X->X) ((iota:R->C) (c j)) ((v:num->X) j))) =
                    group_sum Z {j:num | j < nn} (\i. (ez:R->Y->Y) (c i) (fq
                      (v i)))`
   (LABEL_TAC "hz") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `group_sum (Z:Y group) {j:num | j < nn}
      (\j. (fq:X->Y) ((e':C->X->X) ((iota:R->C) ((c:num->R) j)) ((v:num->X)
        j)))` THEN
    CONJ_TAC THENL
     [USE_THEN "psum" (MP_TAC o BETA_RULE o SPECL [`nn:num`;
        `\j:num. (e':C->X->X) ((iota:R->C) ((c:num->R) j)) ((v:num->X) j)`])
          THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "sc" MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "vc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC
        THEN
      REPEAT STRIP_TAC THEN USE_THEN "lin" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "vc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G
                  {y | ?i x. (i:num) < rr /\ x IN group_carrier G /\
                             y = group_mul G ((e':C->X->X) ((t:num->C) i) x)
                                   (group_inv G x)})
                SUBSET group_kernel (G,Z) (fq:X->Y)` (LABEL_TAC "pker") THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[MATCH_MP SUBGROUP_GROUP_KERNEL th])
      THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; group_kernel] THEN X_GEN_TAC `y:X` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC))
      THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `(e':C->X->X) (t (i:num)) x IN group_carrier G` ASSUME_TAC
      THENL
     [USE_THEN "gm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "tc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    USE_THEN "pmul" (fun th -> SIMP_TAC[th; GROUP_INV;
      ASSUME `(e':C->X->X) (t (i:num)) x IN group_carrier G`;
      ASSUME `(x:X) IN group_carrier G`]) THEN
    USE_THEN "pinv" (fun th -> SIMP_TAC[th; ASSUME `(x:X) IN group_carrier
      G`]) THEN
    USE_THEN "tinv" (fun th -> SIMP_TAC[th; ASSUME `(x:X) IN group_carrier G`;
      ASSUME `(i:num) < rr`]) THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN USE_THEN "pc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `(Z:Y group,(ez:R->Y->Y))`; `{j:num | j < nn}`]
    MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN DISCH_THEN
    MATCH_MP_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (BETA_RULE (ISPECL [`r:R ring`; `{j:num |
    j < nn}`;
    `Z:Y group`; `ez:R->Y->Y`; `\i:num. (fq:X->Y) ((v:num->X) i)`]
    MODULE_HOMOMORPHISM_FREE_MODULE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pc" MATCH_MP_TAC THEN USE_THEN "vc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [module_homomorphism]) THEN
  REWRITE_TAC[FREE_MODULE; isomorphic_module; module_isomorphism] THEN
  EXISTS_TAC `\c:num->R. group_sum (Z:Y group) {j:num | j < nn}
    (\i. (ez:R->Y->Y) (c i) ((fq:X->Y) ((v:num->X) i)))` THEN
  ASM_REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM; GROUP_MONOMORPHISM_ALT;
    group_epimorphism] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  BETA_TAC THEN REWRITE_TAC[RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:num->R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC
      "ce")
      (LABEL_TAC "cc")) (K ALL_TAC)) (LABEL_TAC "c0")) THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{j:num | j < nn}` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN
    CONJ_TAC THENL [REWRITE_TAC[IN] THEN USE_THEN "ce" ACCEPT_TAC; ALL_TAC]
      THEN
    X_GEN_TAC `j0:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "kk" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM] THEN
    USE_THEN "cc" (fun cc -> USE_THEN "hz" (fun th -> USE_THEN "c0" (fun c0 ->
      REWRITE_TAC[MATCH_MP th cc; c0])));
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN BETA_TAC THEN
  X_GEN_TAC `z:Y` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->R` (CONJUNCTS_THEN2 SUBST1_TAC
     ASSUME_TAC)) THEN
    REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  DISCH_TAC THEN REMOVE_THEN "onto" (MP_TAC o SPEC `z:Y`) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o
    SYM))) THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->R` (CONJUNCTS_THEN2 (LABEL_TAC "cc")
    (LABEL_TAC "ck"))) THEN
  EXISTS_TAC `RESTRICTION {j:num | j < nn} (c:num->R)` THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `(fq:X->Y) (group_sum G {j:num | j < nn}
      (\j. (e':C->X->X) ((iota:R->C) ((c:num->R) j)) ((v:num->X) j)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `group_mul G (x:X) (group_inv G (group_sum G {j:num | j <
       nn}
         (\j. (e':C->X->X) ((iota:R->C) ((c:num->R) j)) ((v:num->X) j))))
         IN group_kernel (G,Z) (fq:X->Y)` MP_TAC THENL
       [USE_THEN "pker" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        USE_THEN "ck" ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      USE_THEN "pmul" (fun th -> SIMP_TAC[th; GROUP_INV; GROUP_SUM;
        ASSUME `(x:X) IN group_carrier G`]) THEN
      USE_THEN "pinv" (fun th -> SIMP_TAC[th; GROUP_SUM]) THEN
      USE_THEN "pc" (fun th -> SIMP_TAC[GSYM group_div; GROUP_DIV_EQ_ID; th;
        GROUP_SUM;
        ASSUME `(x:X) IN group_carrier G`]);
      USE_THEN "cc" (fun cc -> USE_THEN "hz" (fun th -> REWRITE_TAC[MATCH_MP
        th cc])) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; RESTRICTION]
        THEN
      BETA_TAC THEN SIMP_TAC[]];
    MP_TAC(ISPECL [`{j:num | j < nn}`; `c:num->R`]
      RESTRICTION_IN_EXTENSIONAL) THEN
    REWRITE_TAC[IN];
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM
      ACCEPT_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < nn}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ra99_tb_kk: iaavoid.ml, class V. *)

let ML_IAC_RA99_TB_KK = prove
 (`!(Rinf:C ring) (G:X group) (e':C->X->X) (t:num->C) rr.
     module Rinf (G,e') /\ (!i. i < rr ==> t i IN ring_carrier Rinf)
     ==> !bb x. x IN group_carrier G
                ==> group_mul G (e' (ring_product Rinf {i:num | i < rr}
                                      (\i. ring_pow Rinf (t i) (bb i))) x)
                                (group_inv G x) IN
                    group_carrier(subgroup_generated G
                      {y | ?i x. i < rr /\ x IN group_carrier G /\
                                 y = group_mul G (e' (t i) x) (group_inv G
                                   x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `KK = group_carrier(subgroup_generated (G:X group)
                      {y | ?i x. (i:num) < rr /\ x IN group_carrier G /\
                           y = group_mul G ((e':C->X->X) (t i) x) (group_inv
                             G x)})` THEN
  SUBGOAL_THEN `(!a b:X. a IN KK /\ b IN KK ==> group_mul G a b IN KK) /\
                group_id G IN (KK:X->bool)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KK" THEN
    MP_TAC(ISPECL [`G:X group`; `{y | ?i x. (i:num) < rr /\ x IN
      group_carrier G /\
       y = group_mul G ((e':C->X->X) (t i) x) (group_inv G x)}`]
       SUBGROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[subgroup_of] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i x. (i:num) < rr /\ x IN group_carrier G
                ==> group_mul G ((e':C->X->X) (t i) x) (group_inv G x) IN KK`
   (LABEL_TAC "kt") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "KK" THEN MATCH_MP_TAC
     SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b x. (a IN ring_carrier Rinf /\
             (!x. x IN group_carrier G
                  ==> group_mul G ((e':C->X->X) a x) (group_inv G x) IN KK))
                    /\
            (b IN ring_carrier Rinf /\
             (!x. x IN group_carrier G
                  ==> group_mul G (e' b x) (group_inv G x) IN KK)) /\
            x IN group_carrier G
            ==> group_mul G (e' (ring_mul Rinf a b) x) (group_inv G x) IN KK`
   (LABEL_TAC "cl") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e':C->X->X) b x IN group_carrier G /\
                  e' a (e' b x) IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]) THEN
    SUBGOAL_THEN
     `group_mul G ((e':C->X->X) a (e' b x)) (group_inv G x) =
      group_mul G (group_mul G (e' a (e' b x)) (group_inv G (e' b x)))
                  (group_mul G (e' b x) (group_inv G x))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
       AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i n x. (i:num) < rr /\ x IN group_carrier G
                ==> group_mul G ((e':C->X->X) (ring_pow Rinf (t i) n) x)
                     (group_inv G x) IN KK` (LABEL_TAC "kp") THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN REPEAT STRIP_TAC
     THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th;
       GROUP_MUL_RINV]);
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`Rinf:C ring`;
    `\a:C. a IN ring_carrier Rinf /\
           (!x. x IN group_carrier G
                ==> group_mul G ((e':C->X->X) a x) (group_inv G x) IN KK)`;
    `\i:num. ring_pow Rinf ((t:num->C) i) (bb i)`; `{i:num | i < rr}`]
    RING_PRODUCT_CLOSED)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_1];
      REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP
        MODULE_1_SMUL th; GROUP_MUL_RINV]);
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_POW]];
    SIMP_TAC[ASSUME `(x:X) IN group_carrier G`]]);;

(* ra99_claimb: iaavoid.ml, class V. *)

let ML_IAC_RA99_CLAIMB = prove
 (`!(Rinf:C ring) (G:X group) (e':C->X->X) (t:num->C) (tb:(num->num)->C) rr
    (E:(num->num)->bool) (R:int ring) (W:int->bool) (U:int->bool)
      (D:int->bool)
    (DQ:int->bool) (gb:(num->num)->int) (dm:int->X->X).
     module Rinf (G,e') /\ (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb = ring_product Rinf {i:num | i < rr} (\i. ring_pow Rinf (t
       i) (bb i))) /\
     (!be x. be IN E /\ x IN group_carrier G ==> e' (tb be) x = dm (gb be) x)
       /\
     (!h d x. h IN W /\ d IN W /\ x IN group_carrier G
              ==> dm (ring_mul R h d) x = dm h (dm d x)) /\
     (!d x. d IN W /\ x IN group_carrier G ==> dm d x IN group_carrier G) /\
     (!h x. h IN U /\ x IN group_carrier G ==> dm h x = x) /\
     (!d x. d IN D /\ x IN group_carrier G ==> dm d x = x) /\
     U SUBSET W /\ D SUBSET W /\ DQ SUBSET W /\ (!bb. gb bb IN W) /\
     (!h d. h IN W /\ d IN W ==> ring_mul R h d IN W) /\
     (!u. u IN W ==> ?hh dd be. hh IN U /\ dd IN D /\ be IN E /\
                                u = ring_mul R hh (ring_mul R dd (gb be)))
     ==> group_carrier(subgroup_generated G
           {y | ?d x. d IN DQ /\ x IN group_carrier G /\
                      y = group_mul G (dm d x) (group_inv G x)}) SUBSET
         group_carrier(subgroup_generated G
           {y | ?i x. i < rr /\ x IN group_carrier G /\
                      y = group_mul G (e' (t i) x) (group_inv G x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL
    THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:X` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC))
    THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(d:int) IN W` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?hh dd be. hh IN U /\ dd IN D /\ be IN E /\
                 (d:int) = ring_mul R hh (ring_mul R dd ((gb:(num->num)->int)
                   be))`
   (X_CHOOSE_THEN `hh:int` (X_CHOOSE_THEN `dd:int` (X_CHOOSE_THEN
     `be:num->num`
     STRIP_ASSUME_TAC))) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(hh:int) IN W /\ (dd:int) IN W /\ (gb:(num->num)->int) be IN
    W /\
                ring_mul R dd (gb be) IN W` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(dm:int->X->X) (ring_mul R hh (ring_mul R dd
    ((gb:(num->num)->int) be))) x =
                dm (gb be) x` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(dm:int->X->X) ((gb:(num->num)->int) be) x = (e':C->X->X) (tb
    be) x`
   SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `t:num->C`;
    `rr:num`]
    ML_IAC_RA99_TB_KK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ra105_dim_gen: iaavoid.ml, class V. *)

let ML_IAC_RA105_DIM_GEN = prove
 (`!(r:R ring) (Rinf:C ring) (G:X group) (e':C->X->X) (iota:R->C) (t:num->C)
    (tb:(num->num)->C) rr p (e:num->num) (E:(num->num)->bool) (v:num->X) nn
    (Z:Y group) (ez:R->Y->Y) (fq:X->Y) (R:int ring) (W:int->bool)
      (U:int->bool)
    (D:int->bool) (DQ:int->bool) (gb:(num->num)->int) (dm:int->X->X).
     module Rinf (G,e') /\ ring_homomorphism (r,Rinf) iota /\
     (!i. i < rr ==> t i IN ring_carrier Rinf) /\
     (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
     (!bb x. x < rr
             ==> tb (\i. if i = x then bb i + 1 else bb i) =
                 ring_mul Rinf (t x) (tb bb)) /\
     (!i x. i < rr /\ x IN group_carrier G
            ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)} /\
     FINITE E /\ ~(p = 0) /\
     (!j. j < nn ==> v j IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                   (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier
                     r) /\
                   x = group_sum G (E CROSS {j:num | j < nn})
                        (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z)))))
                          /\
     (!bb. tb bb = ring_product Rinf {i:num | i < rr} (\i. ring_pow Rinf (t
       i) (bb i))) /\
     (!be x. be IN E /\ x IN group_carrier G ==> e' (tb be) x = dm (gb be) x)
       /\
     (!h d x. h IN W /\ d IN W /\ x IN group_carrier G
              ==> dm (ring_mul R h d) x = dm h (dm d x)) /\
     (!d x. d IN W /\ x IN group_carrier G ==> dm d x IN group_carrier G) /\
     (!h x. h IN U /\ x IN group_carrier G ==> dm h x = x) /\
     (!d x. d IN D /\ x IN group_carrier G ==> dm d x = x) /\
     U SUBSET W /\ D SUBSET W /\ DQ SUBSET W /\ (!bb. gb bb IN W) /\
     (!h d. h IN W /\ d IN W ==> ring_mul R h d IN W) /\
     (!u. u IN W ==> ?hh dd be. hh IN U /\ dd IN D /\ be IN E /\
                                u = ring_mul R hh (ring_mul R dd (gb be))) /\
     (!bb. gb bb IN DQ) /\
     ~(ring_1 r = ring_0 r) /\ module r (Z,ez) /\ group_homomorphism (G,Z) fq
       /\
     (!c x. c IN ring_carrier r /\ x IN group_carrier G
            ==> fq (e' (iota c) x) = ez c (fq x)) /\
     (!z. z IN group_carrier Z ==> ?x. x IN group_carrier G /\ fq x = z) /\
     (!d x. d IN DQ /\ x IN group_carrier G ==> fq (dm d x) = fq x) /\
     (!x. x IN group_carrier G /\ fq x = group_id Z
          ==> x IN group_carrier(subgroup_generated G
                {y | ?d x. d IN DQ /\ x IN group_carrier G /\
                           y = group_mul G (dm d x) (group_inv G x)}))
     ==> module_dimension r (Z,ez) = nn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `Rinf:C ring`; `G:X group`; `e':C->X->X`;
    `iota:R->C`;
    `t:num->C`; `tb:(num->num)->C`; `rr:num`; `p:num`; `e:num->num`;
    `E:(num->num)->bool`; `v:num->X`; `nn:num`; `Z:Y group`; `ez:R->Y->Y`;
    `fq:X->Y`] ML_IAC_RA99_DIM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `x:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:num->C) i IN ring_carrier Rinf` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `p EXP (e:num->num) i = 1` THENL
     [MP_TAC(SPECL [`i:num`; `x:X`] (ASSUME `!i x. i < rr /\ x IN
       group_carrier G
        ==> (e':C->X->X) (ring_pow Rinf ((t:num->C) i) (p EXP e i)) x = x`))
          THEN
      REWRITE_TAC[ASSUME `p EXP (e:num->num) i = 1`; ASSUME `(i:num) < rr`;
        ASSUME `x:X IN group_carrier G`] THEN
      SIMP_TAC[RING_POW_1; ASSUME `(t:num->C) i IN ring_carrier Rinf`] THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p EXP (e:num->num) i = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `1 < p EXP (e:num->num) i` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p EXP (e:num->num) i = 1)` THEN
      UNDISCH_TAC `~(p EXP (e:num->num) i = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!j. 0 < p EXP (e:num->num) j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_NZ; EXP_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(\j:num. if j = i then 1 else 0) IN (E:(num->num)->bool)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `E:(num->num)->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN CONJ_TAC THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(j:num) = i` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((j:num) < rr)` THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(tb:(num->num)->C) (\j. if j = i then 1 else 0) = t i`
      ASSUME_TAC
    THENL
     [MP_TAC(BETA_RULE(SPECL [`\j:num. (0:num)`; `i:num`] (ASSUME `!bb x. x <
       rr
        ==> (tb:(num->num)->C) (\i. if i = x then bb i + 1 else bb i) =
            ring_mul Rinf ((t:num->C) x) (tb bb)`))) THEN
      REWRITE_TAC[ADD_CLAUSES; ASSUME `(i:num) < rr`;
        ASSUME `(tb:(num->num)->C) (\i. 0) = ring_1 Rinf`] THEN
      SIMP_TAC[RING_MUL_RID; ASSUME `(t:num->C) i IN ring_carrier Rinf`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`\j:num. if j = i then (1:num) else 0`; `x:X`] (ASSUME
      `!be x. be IN E /\ x IN group_carrier G
              ==> (e':C->X->X) ((tb:(num->num)->C) be) x =
                  (dm:int->X->X) ((gb:(num->num)->int) be) x`)) THEN
    REWRITE_TAC[ASSUME `(\j:num. if j = i then 1 else 0) IN
      (E:(num->num)->bool)`;
      ASSUME `x:X IN group_carrier G`;
      ASSUME `(tb:(num->num)->C) (\j. if j = i then 1 else 0) = t i`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(ASSUME `!d x. d IN DQ /\ x IN group_carrier G
      ==> (fq:X->Y) ((dm:int->X->X) d x) = fq x`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Rinf:C ring`; `G:X group`; `e':C->X->X`; `t:num->C`;
      `tb:(num->num)->C`; `rr:num`; `E:(num->num)->bool`; `R:int ring`;
      `W:int->bool`; `U:int->bool`; `D:int->bool`; `DQ:int->bool`;
      `gb:(num->num)->int`; `dm:int->X->X`] ML_IAC_RA99_CLAIMB) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ra106_onto_triv: iaavoid.ml, class K. *)

let ML_IAC_RA106_ONTO_TRIV = prove
 (`!(G:X group) (H:Y group) (f:X->Y).
     group_homomorphism(G,H) f /\
     (!z. z IN group_carrier H ==> ?y. y IN group_carrier G /\ f y = z) /\
     trivial_group G ==> trivial_group H`,
  REWRITE_TAC[trivial_group; group_homomorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `H:Y group` GROUP_ID) THEN ASM SET_TAC[]);;

(* ra106_iso_triv: iaavoid.ml, class K. *)

let ML_IAC_RA106_ISO_TRIV = prove
 (`!(A:X ring) (M:B group#(X->B->B)) (M':C group#(X->C->C)).
     isomorphic_module A (M,M') ==> (trivial_group (FST M) <=> trivial_group
       (FST M'))`,
  REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
  REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]);;

(* ra106_ker_triv: iaavoid.ml, class K. *)

let ML_IAC_RA106_KER_TRIV = prove
 (`!(G:X group) (H:Y group) (f:X->Y) (s:X->bool).
     (!y. y IN group_carrier G /\ f y = group_id H
          ==> y IN group_carrier(subgroup_generated G s))
     ==> group_homomorphism(G,H) f /\ trivial_group H /\
         (!z. z IN s ==> z = group_id G)
         ==> trivial_group G`,
  REWRITE_TAC[trivial_group; group_homomorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:X group`; `{group_id(G:X group)}`; `s:X->bool`]
    SUBGROUP_GENERATED_MINIMAL) THEN
  MP_TAC(ISPEC `G:X group` GROUP_ID) THEN
  REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN ASM SET_TAC[]);;

(* ra106_dq0: iaavoid.ml, class K. *)

let ML_IAC_RA106_DQ0 = prove
 (`!p N (Tp:num->bool) d.
     (!v:num. v IN Tp ==> v divides N) /\
     d IN cohcarrier_tw_diamonds_at N {}
     ==> d IN cohcarrier_tw_units p N Tp`,
  REWRITE_TAC[cohcarrier_tw_diamonds_at; cohcarrier_tw_units;
    NPRODUCT_CLAUSES;
    DIV_1; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `1:num` THEN
  REWRITE_TAC[COPRIME_1; INT_POW_1] THEN
  MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN EXISTS_TAC `&N:int` THEN
  ASM_SIMP_TAC[GSYM num_divides]);;

(* ra106_u0: iaavoid.ml, class K. *)

let ML_IAC_RA106_U0 = prove
 (`!p M. cohcarrier_tw_units p M ({}:num->bool) =
         group_carrier(unit_group(integer_mod_ring M))`,
  REWRITE_TAC[cohcarrier_tw_units; NOT_IN_EMPTY] THEN SET_TAC[]);;

(* ra106_e_ge: iaavoid.ml, class K. *)

let ML_IAC_RA106_E_GE = prove
 (`!(p:num) (n:num) (q:num) (e:num) (m:num).
     prime p /\ (q == (1:num)) (mod (p EXP n)) /\ q - (1:num) = p EXP e * m /\
     coprime(p,m)
     ==> n <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(2:num) <= p` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `m:num`; `(p:num) EXP e`]
    COPRIME_EXP_DIVPROD) THEN
  ASM_SIMP_TAC[DIVIDES_EXP_LE]);;

(* ra83_quotient_cong: iaavoid.ml, class V. *)

let ML_IAC_RA83_QUOTIENT_CONG = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) n P P' c.
     module r (G,e) /\ submodule r (G,e) n /\
     c IN group_carrier(FST(quotient_module (G,e) n)) /\
     (!x. x IN group_carrier G ==> e P x = e P' x)
     ==> SND(quotient_module (G,e) n) P c =
         SND(quotient_module (G,e) n) P' c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  UNDISCH_TAC `c IN group_carrier(FST(quotient_module (G:B group,e:A->B->B)
    n))` THEN
  REWRITE_TAC[quotient_module] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:B. x IN s ==> (f:B->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
              NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
  ASM_MESON_TAC[subgroup_of; SUBSET]);;

(* ra83_op_sub_scalar: iaavoid.ml, class V. *)

let ML_IAC_RA83_OP_SUB_SCALAR = prove
 (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) op (c:G->A).
     module r (V,e) /\
     (!g. g IN gens ==> c g IN ring_carrier r /\ op g = e (c g))
     ==> !t. t IN ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
             ==> ?a. a IN ring_carrier r /\
                     t = RESTRICTION (group_carrier V) (e a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  MP_TAC(ISPECL
   [`module_bicommutant_family r (V:B group,e:A->B->B) (IMAGE op
     (gens:G->bool))`;
    `IMAGE (\a:A. RESTRICTION (group_carrier V) ((e:A->B->B) a))
           (ring_carrier r)`;
    `IMAGE (\g:G. RESTRICTION (group_carrier V) ((op:G->B->B) g)) gens UNION
     IMAGE (\a:A. RESTRICTION (group_carrier V) ((e:A->B->B) a))
           (ring_carrier r)`]
   SUBRING_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET_REFL] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF]];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[]]);;

(* ra83_op_sub_phi: iaavoid.ml, class V. *)

let ML_IAC_RA83_OP_SUB_PHI = prove
 (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) op (c:G->A).
     module r (V,e) /\
     (!g. g IN gens ==> c g IN ring_carrier r /\ op g = e (c g))
     ==> ring_homomorphism
          (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
          (\a. RESTRICTION (group_carrier V) (e a)) /\
         IMAGE (\a. RESTRICTION (group_carrier V) (e a)) (ring_carrier r) =
         ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> RESTRICTION (group_carrier V) ((e:A->B->B) a) IN
            ring_carrier(module_bicommutant_family r (V,e)
                          (IMAGE (op:G->B->B) gens))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
     THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION] THEN DISJ2_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
      MP_TAC(SPEC_ALL ML_IAC_RA83_OP_SUB_SCALAR) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[]]]);;

(* ra83_module_pullback: iaavoid.ml, class V. *)

let ML_IAC_RA83_MODULE_PULLBACK = prove
 (`!(A:P ring) (T:U ring) (Ri:C ring) (G:B group) (e:P->B->B) (phi:P->U)
    (h:C->U) (sel:C->P).
     module A (G,e) /\ ring_homomorphism (A,T) phi /\
     (!P P' x. P IN ring_carrier A /\ P' IN ring_carrier A /\
               phi P = phi P' /\ x IN group_carrier G
               ==> e P x = e P' x) /\
     ring_homomorphism (Ri,T) h /\
     (!a. a IN ring_carrier Ri ==> sel a IN ring_carrier A /\ phi(sel a) = h
       a)
     ==> module Ri (G,\a x. e (sel a) x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[module_def] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cong") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "sel")) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(e:P->B->B) (ring_add A (sel (a:C)) (sel b)) x` THEN
    CONJ_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(e:P->B->B) (ring_mul A (sel (a:C)) (sel b)) x` THEN
    CONJ_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(e:P->B->B) (ring_1 A) x` THEN
  CONJ_TAC THENL
   [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
    ASM_SIMP_TAC[]]);;

(* ra94_unit_lift: iaavoid.ml, class V. *)

let ML_IAC_RA94_UNIT_LIFT = prove
 (`!(r:R ring) (s:V->bool) (Rinf:C ring) (TT:B ring) (cs:((V->num)->R)->C)
    (h:C->B) (d:B).
     local_ring r /\
     ring_homomorphism(powser_ring r s,Rinf) cs /\
     IMAGE cs (ring_carrier(powser_ring r s)) = ring_carrier Rinf /\
     ring_homomorphism(Rinf,TT) h /\
     IMAGE h (ring_carrier Rinf) = ring_carrier TT /\
     ring_unit TT d
     ==> ?f. f IN ring_carrier(powser_ring r s) /\ h (cs f) = d /\
             ring_unit r (f monomial_1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(powser_ring (r:R ring) (s:V->bool),(TT:B
    ring))
                  (\x. (h:C->B) ((cs:((V->num)->R)->C) x))` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `Rinf:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN ring_carrier TT
                ==> ?f. f IN ring_carrier(powser_ring (r:R ring) (s:V->bool))
                  /\
                        (h:C->B) ((cs:((V->num)->R)->C) f) = z` ASSUME_TAC
                          THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN IMAGE (h:C->B) (IMAGE (cs:((V->num)->R)->C)
                    (ring_carrier(powser_ring (r:R ring) (s:V->bool))))`
                      MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN ring_carrier(powser_ring (r:R ring) (s:V->bool))
                    ==> q monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `s:V->bool`]
     RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ring_unit] (ASSUME `ring_unit (TT:B ring) d`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d':B`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:(V->num)->R` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d':B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:(V->num)->R` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `ring_unit (r:R ring) ((f0:(V->num)->R) monomial_1)` THENL
   [EXISTS_TAC `f0:(V->num)->R` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_add (powser_ring (r:R ring) (s:V->bool)) (f0:(V->num)->R)
                (ring_sub (powser_ring r s) (ring_1 (powser_ring r s))
                  (ring_mul (powser_ring r s) f0 (g0:(V->num)->R)))` THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_1] THEN CONJ_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(powser_ring (r:R ring) (s:V->bool),(TT:B
     ring))
                  (\x. (h:C->B) ((cs:((V->num)->R)->C) x))`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
      [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
       RING_HOMOMORPHISM_1] @ [RING_ADD; RING_SUB; RING_MUL; RING_1])) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `s:V->bool`]
    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
      [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
       RING_HOMOMORPHISM_1] @ [RING_ADD; RING_SUB; RING_MUL; RING_1])) THEN
  SUBGOAL_THEN `(f0:(V->num)->R) monomial_1 IN ring_carrier r /\
                (g0:(V->num)->R) monomial_1 IN ring_carrier r`
                  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r x (ring_sub r (ring_1 r) (ring_mul r x y)) =
                  ring_add r (ring_1 r) (ring_mul r x (ring_sub r (ring_1 r)
                    y))`] THEN
  MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_UNIT_MUL_EQ]);;

(* ra93_hs_lift: iaavoid.ml, class V. *)

let ML_IAC_RA93_HS_LIFT = prove
 (`!(r:R ring) (s:V->bool) (Ri:C ring) (cs:((V->num)->R)->C) (rr:num)
    (f:num->(V->num)->R) (w:num->R).
     FINITE s /\ ring_homomorphism(powser_ring r s,Ri) cs /\
     (!i. i < rr ==> f i IN ring_carrier(powser_ring r s) /\ w i IN
       ring_carrier r /\
                     ring_mul r (f i monomial_1) (w i) = ring_1 r)
     ==> let a = \i:num. ring_sub (powser_ring r s)
                          (ring_mul (powser_ring r s) (f i) (poly_const r (w
                            i)))
                          (ring_1 (powser_ring r s)) in
         ring_homomorphism(powser_ring r {i:num | i < rr},Ri) (cs o
           powser_subst r a) /\
         (!c. c IN ring_carrier r
              ==> (cs o powser_subst r a) (poly_const r c) = cs (poly_const r
                c)) /\
         (!i. i < rr
              ==> (cs o powser_subst r a) (poly_var r i) =
                  ring_sub Ri (ring_mul Ri (cs (f i)) (cs (poly_const r (w
                    i)))) (ring_1 Ri)) /\
         (!q:(num->num)->R. q IN ring_carrier(powser_ring r {i:num | i < rr})
              ==> powser_subst r a q IN ring_carrier(powser_ring r s) /\
                  powser_subst r a q monomial_1 = q monomial_1)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ABBREV_TAC `a = \i:num. ring_sub (powser_ring (r:R ring) (s:V->bool))
                   (ring_mul (powser_ring r s) ((f:num->(V->num)->R) i)
                     (poly_const r ((w:num->R) i)))
                   (ring_1 (powser_ring r s))` THEN
  SUBGOAL_THEN `!v. v IN {i:num | i < rr}
                    ==> (a:num->(V->num)->R) v IN ring_carrier(powser_ring r
                      s) /\
                        a v monomial_1 = ring_0 r` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
    EXPAND_TAC "a" THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1; POWSER_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_powerseries r ((f:num->(V->num)->R) i) /\
                  ring_powerseries r (poly_const r ((w:num->R)
                    i):(V->num)->R)`
      STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[RING_POWERSERIES_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[ring_sub; POWSER_RING_CLAUSES] THEN REWRITE_TAC[poly_add;
      poly_neg] THEN
    ASM_SIMP_TAC[POWSER_MUL_MONOMIAL_1] THEN REWRITE_TAC[poly_const; poly_1]
      THEN
    ASM_SIMP_TAC[RING_ADD_RNEG; RING_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `powser_ring (r:R
     ring) (s:V->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POWSER_SUBST_RING_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POWSER_SUBST_CONST_FINITE THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < rr}`; `s:V->bool`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[o_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `{i:num | i < rr}`; `s:V->bool`;
      `a:num->(V->num)->R`; `i:num`]
           POWSER_SUBST_VAR_FINITE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC
      THEN
    EXPAND_TAC "a" THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let hs = map (C MATCH_MP th)
                 [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
                   RING_HOMOMORPHISM_1] in
      ASM_SIMP_TAC(hs @ [RING_MUL; RING_1; POWSER_CONST]));
    X_GEN_TAC `q:(num->num)->R` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `{i:num | i < rr}`; `s:V->bool`;
       `a:num->(V->num)->R`]
             POWSER_SUBST_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC POWSER_SUBST_CONSTANT_TERM THEN
      UNDISCH_TAC `(q:(num->num)->R) IN ring_carrier(powser_ring r {i:num | i
        < rr})` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]]]);;

(* ra94_hs_data: iaavoid.ml, class V. *)

let ML_IAC_RA94_HS_DATA = prove
 (`!(r:R ring) (s:V->bool) (Ri:C ring) (TT:B ring) (cs:((V->num)->R)->C)
    (h:C->B) (rr:num) (dd:num->B).
     local_ring r /\ FINITE s /\
     ring_homomorphism(powser_ring r s,Ri) cs /\
     IMAGE cs (ring_carrier(powser_ring r s)) = ring_carrier Ri /\
     ring_homomorphism(Ri,TT) h /\
     IMAGE h (ring_carrier Ri) = ring_carrier TT /\
     (!i. i < rr ==> ring_unit TT (dd i))
     ==> ?hs t w.
           ring_homomorphism(powser_ring r {i:num | i < rr},Ri) hs /\
           (!c. c IN ring_carrier r ==> hs (poly_const r c) = cs (poly_const
             r c)) /\
           (!q. q IN ring_carrier(powser_ring r {i:num | i < rr})
                ==> ?q'. q' IN ring_carrier(powser_ring r s) /\ hs q = cs q'
                  /\
                         q' monomial_1 = q monomial_1) /\
           (!i. i < rr
                ==> ring_unit r (w i) /\ t i IN ring_carrier Ri /\ h (t i) =
                  dd i /\
                    hs (poly_var r i) =
                    ring_sub Ri (ring_mul Ri (hs (poly_const r (w i))) (t i))
                      (ring_1 Ri))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:num. ?f:(V->num)->R. i < rr
        ==> f IN ring_carrier(powser_ring (r:R ring) (s:V->bool)) /\
            (h:C->B) ((cs:((V->num)->R)->C) f) = (dd:num->B) i /\
            ring_unit r (f monomial_1)` MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < rr` THEN
     ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_IAC_RA94_UNIT_LIFT THEN EXISTS_TAC `Ri:C ring` THEN
    EXISTS_TAC `TT:B ring` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:num->(V->num)->R`)] THEN
  MP_TAC(ISPECL [`r:R ring`; `s:V->bool`; `Ri:C ring`; `cs:((V->num)->R)->C`;
    `rr:num`;
                 `f:num->(V->num)->R`; `\i. ring_inv r ((f:num->(V->num)->R)
                   i monomial_1)`]
         ML_IAC_RA93_HS_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC
     RING_INV THEN
    ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(fun th -> EXISTS_TAC (rand(concl(CONJUNCT1 th))) THEN
    STRIP_ASSUME_TAC th) THEN
  EXISTS_TAC `\i. (cs:((V->num)->R)->C) ((f:num->(V->num)->R) i)` THEN
  EXISTS_TAC `\i. ring_inv r ((f:num->(V->num)->R) i monomial_1)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th)
    &&
    can (find_term ((=) `ring_unit:R ring->R->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv r ((f:num->(V->num)->R) i monomial_1) IN
    ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV THEN ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_HOMOMORPHISM_IN_CARRIER] THEN
  TRY(CONJ_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POWSER_CONST]);;

(* ra94_box_facts: iaavoid.ml, class V. *)

let ML_IAC_RA94_BOX_FACTS = prove
 (`!(E:(num->num)->bool) (rr:num) (p:num) (e:num->num).
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                        (!i. ~(i < rr) ==> be i = 0)}
     ==> (!m b. m IN E /\ monomial_divides b m ==> b IN E) /\
         (!m. m IN E ==> monomial_vars m SUBSET {i:num | i < rr})`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[monomial_divides; monomial_vars; IN_ELIM_THM; SUBSET] THEN
  MESON_TAC[LET_TRANS; ARITH_RULE `(n:num) <= 0 <=> n = 0`]);;

(* ra96_dm_pow: iaavoid.ml, class V. *)

let ML_IAC_RA96_DM_POW = prove
 (`!(R:A ring) (T:B ring) (dm:A->B) u n.
     ring_unit R u /\ dm (ring_1 R) = ring_1 T /\
     (!d d'. ring_unit R d /\ ring_unit R d'
             ==> ring_mul T (dm d) (dm d') = dm (ring_mul R d d'))
     ==> ring_pow T (dm u) n = dm (ring_pow R u n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; RING_UNIT_POW]);;

(* ra96_eprime_triv: iaavoid.ml, class V. *)

let ML_IAC_RA96_EPRIME_TRIV = prove
 (`!(Rinf:C ring) (TT:B ring) (h:C->B) (G:X group) (e':C->X->X) (A:Y ring)
    (act:Y->X->X) (res:Y->B) (Z:D ring) (dm:D->B) (H:D->bool) (a:C) (u:D)
      (n:num).
     ring_homomorphism(Rinf,TT) h /\ module Rinf (G,e') /\
     a IN ring_carrier Rinf /\ h a = ring_pow TT (dm u) n /\
     ring_unit Z u /\ ring_pow Z u n IN H /\ ring_1 Z IN H /\
     (!v. v IN H ==> dm v = ring_1 TT) /\
     (!d d'. ring_unit Z d /\ ring_unit Z d'
             ==> ring_mul TT (dm d) (dm d') = dm (ring_mul Z d d')) /\
     (!b P x. b IN ring_carrier Rinf /\ P IN ring_carrier A /\ res P = h b /\
       x IN group_carrier G
              ==> e' b x = act P x) /\
     (!b. b IN ring_carrier Rinf ==> ?P. P IN ring_carrier A /\ res P = h b)
     ==> !x. x IN group_carrier G ==> e' a x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:C->B) a = h (ring_1 Rinf)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(dm:D->B) (ring_1 Z) = ring_1 TT` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Z:D ring`; `TT:B ring`; `dm:D->B`; `u:D`; `n:num`]
      ML_IAC_RA96_DM_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 Rinf IN ring_carrier (Rinf:C ring)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_1]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `P0:Y` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `ring_1 Rinf IN ring_carrier (Rinf:C ring)`)) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(act:Y->X->X) P0 x` THEN CONJ_TAC
    THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(e':C->X->X) (ring_1 Rinf) x` THEN
    CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[MODULE_1_SMUL]]);;

(* ra93_tb: iaavoid.ml, class V. *)

let ML_IAC_RA93_TB = prove
 (`!(S:B ring) (t:num->B) (rr:num).
     (!i. i < rr ==> t i IN ring_carrier S)
     ==> let tb = \b:num->num. ring_product S {i:num | i < rr} (\i. ring_pow
       S (t i) (b i)) in
         (!b. tb b IN ring_carrier S) /\ tb (\i:num. 0) = ring_1 S /\
         (!b x. x < rr
                ==> tb (\i:num. if i = x then b i + 1 else b i) = ring_mul S
                  (t x) (tb b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    BETA_TAC THEN
  REWRITE_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN REWRITE_TAC[RING_POW_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:num->num`; `x:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {i:num | i < rr} /\ x IN {i:num | i < rr}`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `\i:num. ring_pow S ((t:num->B) i) (if i = x
    then b i + 1 else b i)`;
                 `{i:num | i < rr}`; `x:num`] RING_PRODUCT_DELETE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`S:B ring`; `\i:num. ring_pow S ((t:num->B) i) (b i)`;
                 `{i:num | i < rr}`; `x:num`] RING_PRODUCT_DELETE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_product S ({i:num | i < rr} DELETE x)
      (\i:num. ring_pow S ((t:num->B) i) (if i = x then b i + 1 else b i)) =
    ring_product S ({i:num | i < rr} DELETE x) (\i:num. ring_pow S (t i) (b
      i))`
   SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[GSYM ADD1; ring_pow] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_PRODUCT]);;

(* ra80_coset_perm: iaavoid.ml, class V. *)

let ML_IAC_RA80_COSET_PERM = prove
 (`!(G:A group) (H:A->bool) (D0:A->bool) (d:A).
     H subgroup_of G /\ D0 SUBSET group_carrier G /\
     (!u. u IN group_carrier G
          ==> ?!d0. d0 IN D0 /\ group_mul G u (group_inv G d0) IN H) /\
     d IN group_carrier G
     ==> ?sg. (!d0. d0 IN D0
                    ==> sg d0 IN D0 /\
                        group_mul G (group_mul G d0 d) (group_inv G (sg d0))
                        IN H) /\
              (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                        ==> d0 = d0')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!d0:A. d0 IN D0
           ==> ?s. s IN D0 /\
                   group_mul G (group_mul G d0 d) (group_inv G s) IN H`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "u" (MP_TAC o SPEC `group_mul G (d0:A) d`) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg:A->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `sg:A->A` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `a':A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN group_carrier G /\ a' IN group_carrier G /\
    (sg:A->A) a IN group_carrier G /\ sg a' IN group_carrier G /\
    group_mul G (group_mul G a d) (group_inv G (sg a)) IN H /\
    group_mul G (group_mul G a' d) (group_inv G (sg a')) IN H`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> group_mul G (group_mul G x y) (group_inv G y) = x) /\
    (!x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> group_mul G (group_mul G x (group_inv G y)) y = x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LINV;
             GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (a:A) (group_inv G a') IN H` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G (a:A) (group_inv G a') =
      group_mul G (group_mul G (group_mul G a d) (group_inv G (sg a)))
       (group_inv G (group_mul G (group_mul G a' d) (group_inv G (sg a'))))`
    SUBST1_TAC THENL
     [REMOVE_THEN "u" (K ALL_TAC) THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (a:A) (group_inv G a) IN H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
  USE_THEN "u" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ra80_free_perm: iaavoid.ml, class V. *)

let ML_IAC_RA80_FREE_PERM = prove
 (`!(r:R ring) M (H:int->bool) S (k:K ring) (alg:R->K)
    (thetabar:num+int->K) d d0 s y.
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     d IN group_carrier(unit_group(integer_mod_ring M)) /\
     d0 IN group_carrier(unit_group(integer_mod_ring M)) /\
     s IN group_carrier(unit_group(integer_mod_ring M)) /\
     group_mul (unit_group(integer_mod_ring M))
      (group_mul (unit_group(integer_mod_ring M)) d0 d)
      (group_inv (unit_group(integer_mod_ring M)) s) IN H /\
     y IN group_carrier(FST(cohcarrier_ml_at r M H S k alg thetabar))
     ==> SND(cohcarrier_ml_at r M H S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar (poly_var r (INR d)))
          (SND(cohcarrier_ml_at r M H S k alg thetabar)
            (cohcarrier_ml_at_frac r M S k alg thetabar
              (poly_var r (INR d0))) y) =
         SND(cohcarrier_ml_at r M H S k alg thetabar)
          (cohcarrier_ml_at_frac r M S k alg thetabar (poly_var r (INR s)))
          y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `h = group_mul (unit_group(integer_mod_ring M))
         (group_mul (unit_group(integer_mod_ring M)) d0 d)
         (group_inv (unit_group(integer_mod_ring M)) s)` THEN
  SUBGOAL_THEN `(h:int) IN H` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `h IN group_carrier(unit_group(integer_mod_ring M)) /\
    ring_mul (integer_mod_ring M) h s = ring_mul (integer_mod_ring M) d0 d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "h" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_mul (unit_group(integer_mod_ring M)) h s` THEN
    CONJ_TAC THENL [REWRITE_TAC[UNIT_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_mul (unit_group(integer_mod_ring M)) d0 d` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[UNIT_GROUP]] THEN
    EXPAND_TAC "h" THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID; GROUP_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ML_IAC_RA79_ML_DIAM_MUL] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                 `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `h:int`;
                 `s:int`] ML_IAC_RA79_ML_DIAM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; ML_IAC_RA79_ML_DIAM_TRIV]));;

(* ra80_rep_perm: iaavoid.ml, class V. *)

let ML_IAC_RA80_REP_PERM = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (D0:int->bool)
    (b:B->bool) (w:int#B->B) a (sg:int->int) (ti:int->int) (c:int#B->R).
     module A (G,e) /\ ring_homomorphism (r,A) sc /\ FINITE D0 /\ FINITE b /\
     a IN ring_carrier A /\
     (!z. z IN D0 CROSS b ==> w z IN group_carrier G /\ c z IN ring_carrier r)
       /\
     (!d0. d0 IN D0
           ==> sg d0 IN D0 /\ ti d0 IN D0 /\ sg (ti d0) = d0 /\ ti (sg d0) =
             d0) /\
     (!d0 y. d0 IN D0 /\ y IN b ==> e a (w(d0,y)) = w(sg d0,y))
     ==> e a (group_sum G (D0 CROSS b) (\z. e (sc (c z)) (w z))) =
         group_sum G (D0 CROSS b) (\z. e (sc (c (ti (FST z),SND z))) (w z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
                 `(D0:int->bool) CROSS (b:B->bool)`; `w:int#B->B`;
                 `c:int#B->R`; `a:S`] ML_IAC_RA80_SUM_SMUL) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\z:int#B. ((sg:int->int) (FST z),SND z)) (D0 CROSS b) =
    (D0:int->bool) CROSS (b:B->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (G:B group)
     (IMAGE (\z:int#B. ((sg:int->int) (FST z),SND z)) (D0 CROSS b))
     (\z. (e:S->B->B) ((sc:R->S) (c ((ti:int->int) (FST z),SND z)))
            ((w:int#B->B) z))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `\z:int#B. ((sg:int->int) (FST z),SND z)`;
                 `\z. (e:S->B->B) ((sc:R->S) (c ((ti:int->int) (FST z),SND
                   z)))
                        ((w:int#B->B) z)`;
                 `(D0:int->bool) CROSS (b:B->bool)`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_DEF] THEN ASM_SIMP_TAC[]);;

(* ra88_qb_xsum: iaavoid.ml, class V. *)

let ML_IAC_RA88_QB_XSUM = prove
 (`!(r:R ring) (G:B group) (er:R->B->B) (G0:C group) (e0:R->C->C) (pq:B->C)
    (E:L->bool) (v:L->B) (fl:L->B->R) (c:L->R).
     module r (G,er) /\ module r (G0,e0) /\
     module_homomorphism r ((G,er),(G0,e0)) pq /\ FINITE E /\
     (!k. k IN E ==> v k IN group_carrier G /\ c k IN ring_carrier r) /\
     (!k x. k IN E /\ x IN group_carrier G ==> fl k x IN ring_carrier r) /\
     (!k x y. k IN E /\ x IN group_carrier G /\ y IN group_carrier G
              ==> fl k (group_mul G x y) = ring_add r (fl k x) (fl k y)) /\
     (!k k' a. k IN E /\ k' IN E /\ a IN ring_carrier r
               ==> fl k' (er a (v k)) = if k = k' then a else ring_0 r)
     ==> group_sum G E (\k. er (c k) (v k)) IN group_carrier G /\
         pq (group_sum G E (\k. er (c k) (v k))) =
         group_sum G0 E (\k. e0 (c k) (pq (v k))) /\
         !k'. k' IN E ==> fl k' (group_sum G E (\k. er (c k) (v k))) = c k'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GROUP_SUM] THEN
  SUBGOAL_THEN `abelian_group (G:B group) /\ abelian_group (G0:C group)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP
   (ISPECL [`r:R ring`; `G:B group`; `er:R->B->B`] MODULE_SMUL)
   (ASSUME `module (r:R ring) (G:B group,er:R->B->B)`)) THEN
  UNDISCH_TAC `module_homomorphism (r:R ring)
    ((G:B group,er:R->B->B),(G0:C group,e0:R->C->C)) (pq:B->C)` THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `G0:C group`; `pq:B->C`; `E:L->bool`;
                   `\k. (er:R->B->B) ((c:L->R) k) ((v:L->B) k)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k':L` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `ring_additive_group(r:R ring)`;
                 `(fl:L->B->R) k'`; `E:L->bool`;
                 `\k. (er:R->B->B) ((c:L->R) k) ((v:L->B) k)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:R ring) (E:L->bool)
     (\k. if k = k' then (c:L->R) k else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* ra88_qb_exists: iaavoid.ml, class V. *)

let ML_IAC_RA88_QB_EXISTS = prove
 (`!(r:R ring) (G0:C group) (e0:R->C->C) (s:K->bool) (E:L->bool)
    (cl:K->L) (u:L->C) (c:K->R).
     module r (G0,e0) /\ FINITE E /\
     (!k. k IN E ==> u k IN group_carrier G0) /\
     (!z. z IN s ==> cl z IN E /\ c z IN ring_carrier r)
     ==> ?c'. EXTENSIONAL E c' /\ (!k. k IN E ==> c' k IN ring_carrier r) /\
              group_sum G0 s (\z. e0 (c z) (u (cl z))) =
              group_sum G0 E (\k. e0 (c' k) (u k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G0:C group`; `e0:R->C->C`] MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`r:R ring`; `G0:C group`; `e0:R->C->C`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `?c'. (!k. k IN E ==> c' k IN ring_carrier r) /\
         group_sum (G0:C group) (s:K->bool)
           (\z. (e0:R->C->C) ((c:K->R) z) ((u:L->C) ((cl:K->L) z))) =
         group_sum G0 E (\k. e0 (c' k) (u k))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c':L->R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (E:L->bool) (c':L->R)` THEN
    ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION]
      THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]] THEN
  MP_TAC(ISPECL
   [`\y. ?c'. (!k. k IN E ==> c' k IN ring_carrier r) /\
              y = group_sum (G0:C group) (E:L->bool)
                    (\k. (e0:R->C->C) (c' k) ((u:L->C) k))`;
    `G0:C group`; `s:K->bool`;
    `\z. (e0:R->C->C) ((c:K->R) z) ((u:L->C) ((cl:K->L) z))`]
   GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\k:L. ring_0(r:R ring)` THEN REWRITE_TAC[RING_0] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:L->R` STRIP_ASSUME_TAC)
                       (X_CHOOSE_THEN `c2:L->R` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\k:L. ring_add (r:R ring) (c1 k) (c2 k)` THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:R ring`; `G0:C group`; `e0:R->C->C`;
       `r:R ring`; `\x:R. x`; `E:L->bool`; `u:L->C`; `c1:L->R`; `c2:L->R`]
      ML_IAC_RA80_SUM_ADD)) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ID];
    X_GEN_TAC `z:K` THEN STRIP_TAC THEN
    EXISTS_TAC `\k:L. if k = (cl:K->L) z then (c:K->R) z else ring_0 r` THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (G0:C group) (E:L->bool)
       (\k. if k = (cl:K->L) z then (e0:R->C->C) ((c:K->R) z) ((u:L->C) k)
            else group_id G0)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_EQ_DELTA THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:L` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]]);;

(* ra92_reindex: iaavoid.ml, class V. *)

let ML_IAC_RA92_REINDEX = prove
 (`!(r:R ring) (G:M group) (sc:R->M->M) (E:X->bool) (b:Y->bool) (yy:num->Y) nn
    (ww:X#Y->M) (x:M).
     abelian_group G /\
     (!j. j < nn ==> yy j IN b) /\ (!y. y IN b ==> ?!j. j < nn /\ yy j = y) /\
     (?!c. EXTENSIONAL (E CROSS b) c /\ (!z. z IN E CROSS b ==> c z IN
       ring_carrier r) /\
           x = group_sum G (E CROSS b) (\z. sc (c z) (ww z)))
     ==> ?!c. EXTENSIONAL (E CROSS {j | j < nn}) c /\
              (!k. k IN E CROSS {j | j < nn} ==> c k IN ring_carrier r) /\
              x = group_sum G (E CROSS {j | j < nn}) (\k. sc (c k) (ww (FST
                k,yy (SND k))))`,
  let ext = prove
   (`!s (f:A->B). EXTENSIONAL s f <=> (!x. ~(x IN s) ==> f x = ARB)`,
    REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c0:X#Y->R` STRIP_ASSUME_TAC)
       ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(E:X->bool) CROSS (b:Y->bool) = IMAGE (\k. FST k,(yy:num->Y)
    (SND k)) (E CROSS {j:num | j < nn})`
   ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE;
     EXISTS_PAIR_THM; PAIR_EQ;
                IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k k'. k IN (E:X->bool) CROSS {j:num | j < nn} /\ k' IN E
    CROSS {j | j < nn} /\
                       (FST k,(yy:num->Y) (SND k)) = (FST k',yy (SND k')) ==>
                         k = k'`
   ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
     ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:X#Y->M. group_sum G (E CROSS b) f =
                           group_sum G (E CROSS {j:num | j < nn}) (\k. f (FST
                             k,(yy:num->Y) (SND k)))`
   ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `\k:X#num. FST k,(yy:num->Y) (SND k)`;
      `f:X#Y->M`;
                   `(E:X->bool) CROSS {j:num | j < nn}`] GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
                                     lhs(concl th) = `(E:X->bool) CROSS
                                       (b:Y->bool)`)) THEN
  ABBREV_TAC `idx = \y:Y. @j:num. j < nn /\ (yy:num->Y) j = y` THEN
  SUBGOAL_THEN `(!y. y IN b ==> (idx:Y->num) y < nn /\ (yy:num->Y) (idx y) =
    y) /\
                (!j. j < nn ==> idx (yy j) = j)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "idx" THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
       ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `\k:X#num. if k IN E CROSS {j:num | j < nn}
                          then (c0:X#Y->R) (FST k,(yy:num->Y) (SND k)) else
                            ARB` THEN
    REWRITE_TAC[ext] THEN
    SUBGOAL_THEN `!k:X#num. k IN E CROSS {j:num | j < nn}
                            ==> (FST k,(yy:num->Y) (SND k)) IN E CROSS b`
                              ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
       ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:M`
                              then SUBST1_TAC th else failwith "x") THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:X#num->R`; `c2:X#num->R`] THEN REWRITE_TAC[ext]
    THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c:X#num->R.
      (!k. k IN E CROSS {j:num | j < nn} ==> c k IN ring_carrier r) /\
      (x:M) = group_sum (G:M group) (E CROSS {j | j < nn})
               (\k. (sc:R->M->M) (c k) ((ww:X#Y->M) (FST k,(yy:num->Y) (SND
                 k))))
      ==> EXTENSIONAL (E CROSS b)
           (\z. if z IN E CROSS b then c (FST z,(idx:Y->num) (SND z)) else
             ARB) /\
          (!z. z IN E CROSS b
               ==> (if z IN E CROSS b then c (FST z,idx (SND z)) else ARB) IN
                 ring_carrier r) /\
          x = group_sum G (E CROSS b)
               (\z. sc (if z IN E CROSS b then c (FST z,idx (SND z)) else
                 ARB) (ww z))`
   ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ext] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:M` &&
                                 free_in `c:X#num->R` (concl th)
                              then SUBST1_TAC th else failwith "x") THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        is_eq(snd(dest_forall(concl th)))
                            then REWRITE_TAC[th] else failwith "K3") THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS;
        IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\z:X#Y. if z IN E CROSS b then (c1:X#num->R) (FST z,(idx:Y->num) (SND
     z)) else ARB`;
    `\z:X#Y. if z IN E CROSS b then (c2:X#num->R) (FST z,(idx:Y->num) (SND
      z)) else ARB`] o
   check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl
     th))) = 2 &&
                    is_imp(snd(strip_forall(concl th))))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM
     ACCEPT_TAC;
    DISCH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`e1:X`; `j1:num`] THEN
  ASM_CASES_TAC `(e1:X) IN E /\ (j1:num) < (nn:num)` THENL
   [POP_ASSUM STRIP_ASSUME_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `(e1:X),(yy:num->Y) j1` o
      check (fun th -> is_eq(concl th) && is_abs(lhs(concl th)))) THEN
    REWRITE_TAC[IN_CROSS] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `~((e1:X,j1) IN E CROSS {j:num | j < nn})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM]; ASM_SIMP_TAC[]]]);;

(* ra90_dlog: iaavoid.ml, class K. *)

let ML_IAC_RA90_DLOG = prove
 (`!p q e m (g:num).
     prime q /\ q - 1 = p EXP e * m /\ coprime(p,m) /\ order q g = q - 1
     ==> ?dl. (!x. coprime(x,q) ==> dl x < q - 1 /\ (x == g EXP dl x) (mod
       q)) /\
              (!x y. (x == y) (mod q) ==> dl x = dl y) /\
              (!k. k < q - 1 ==> dl (g EXP k) = k) /\
              (!x y. coprime(x,q) /\ coprime(y,q)
                     ==> (dl x MOD p EXP e = dl y MOD p EXP e <=>
                          (x EXP m == y EXP m) (mod q))) /\
              (!x c. coprime(x,q) /\ coprime(c,p) /\ (x EXP c == 1) (mod q)
                     ==> (x EXP m == 1) (mod q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q - 1 = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q,g:num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ORDER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `q - 1 = p EXP e * m` THEN
     ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `dl = \x. @k. k < q - 1 /\ (x == g EXP k) (mod q)` THEN
  SUBGOAL_THEN `!x. coprime(x,q) ==> dl x < q - 1 /\ (x == g EXP dl x) (mod
    q)` ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN EXPAND_TAC "dl" THEN REWRITE_TAC[]
     THEN
    CONV_TAC SELECT_CONV THEN MATCH_MP_TAC PRIMITIVE_ROOT_SURJECTIVE_PRIME
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `dl:num->num` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "dl" THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[CONG_TRANS;
      CONG_SYM];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN EXPAND_TAC "dl" THEN REWRITE_TAC[]
      THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
     [ASM_SIMP_TAC[ORDER_DIVIDES_EXPDIFF; CONG] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `q - 1`] MOD_LT) THEN MP_TAC(SPECL [`j:num`; `q
        - 1`] MOD_LT) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[CONG_REFL]];
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x EXP m == y EXP m) (mod q) <=>
                  ((g:num) EXP (dl x * m) == g EXP (dl y * m)) (mod q)`
                    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_EXP] THEN
      SUBGOAL_THEN `(x EXP m == ((g:num) EXP dl x) EXP m) (mod q) /\
                    (y EXP m == ((g:num) EXP dl y) EXP m) (mod q)` MP_TAC
                      THENL
       [CONJ_TAC THEN MATCH_MP_TAC CONG_EXP THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MESON_TAC[CONG_TRANS; CONG_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ORDER_DIVIDES_EXPDIFF] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[CONG_MULT_LCANCEL_ALL] THEN
    ASM_REWRITE_TAC[CONG];
    MAP_EVERY X_GEN_TAC [`x:num`; `c:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x EXP c == ((g:num) EXP dl x) EXP c) (mod q) /\
                  (x EXP m == ((g:num) EXP dl x) EXP m) (mod q)`
                    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONG_EXP THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(p EXP e) divides ((dl:num->num) (x:num))` MP_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `c:num` THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[COPRIME_REXP] THEN
      TRY(CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[COPRIME_SYM]]) THEN
      SUBGOAL_THEN `((g:num) EXP ((dl:num->num) (x:num) * c) == 1) (mod q)`
        MP_TAC THENL
       [REWRITE_TAC[GSYM EXP_EXP] THEN ASM_MESON_TAC[CONG_TRANS; CONG_SYM];
         ALL_TAC] THEN
      ASM_REWRITE_TAC[ORDER_DIVIDES] THEN
      REWRITE_TAC[divides] THEN STRIP_TAC THEN EXISTS_TAC `m * x':num` THEN
      UNDISCH_TAC `(dl:num->num) (x:num) * c = (p EXP e * m) * x'` THEN
      CONV_TAC NUM_RING;
      ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `((g:num) EXP (dl:num->num)
      (x:num)) EXP m` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXP_EXP] THEN
      REWRITE_TAC[ORDER_DIVIDES] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN EXISTS_TAC `t:num` THEN
    REWRITE_TAC[MULT_AC]]);;

(* ra90_crt_family: iaavoid.ml, class K. *)

let ML_IAC_RA90_CRT_FAMILY = prove
 (`!(s:A->bool) (f:A->num) (a:A->num).
     FINITE s /\ (!i j. i IN s /\ j IN s /\ ~(i = j) ==> coprime(f i,f j))
     ==> (?x. !i. i IN s ==> (x == a i) (mod f i)) /\
         (!x y. (x == y) (mod nproduct s f) <=> !i. i IN s ==> (x == y) (mod
           f i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG
    THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; CONG_MOD_1]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `s:A->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x0:num`) ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(f(j:A),nproduct s (f:A->num))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[IN_INSERT]; ALL_TAC]
     THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; CONG_CHINESE_EQ; FORALL_IN_INSERT] THEN
  MP_TAC(SPECL [`f(j:A):num`; `nproduct s (f:A->num)`; `a(j:A):num`; `x0:num`]
    CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x0:num` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(x == x0) (mod (nproduct s (f:A->num)))` THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ra91_gb_num: iaavoid.ml, class K. *)

let ML_IAC_RA91_GB_NUM = prove
 (`!N rr (qq:num->num) (g:num->num).
     ~(N = 0) /\ (!i. i < rr ==> prime(qq i)) /\
     (!i j. i < rr /\ j < rr /\ qq i = qq j ==> i = j) /\
     (!i. i < rr ==> coprime(qq i,N)) /\ (!i. i < rr ==> coprime(g i,qq i))
     ==> ~(N * nproduct (IMAGE qq {i | i < rr}) I = 0) /\
         (!x y. (x == y) (mod (N * nproduct (IMAGE qq {i | i < rr}) I)) <=>
                (!i. i < rr ==> (x == y) (mod qq i)) /\ (x == y) (mod N)) /\
         ?gn. !b. gn b < N * nproduct (IMAGE qq {i | i < rr}) I /\
                  coprime(gn b,N * nproduct (IMAGE qq {i | i < rr}) I) /\
                  (!i. i < rr ==> (gn b == g i EXP b i) (mod qq i)) /\ (gn b
                    == 1) (mod N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nproduct (IMAGE (qq:num->num) {i | i < rr}) I = nproduct {i |
    i < rr} qq`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`qq:num->num`; `I:num->num`; `{i:num | i < rr}`]
     NPRODUCT_IMAGE) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  ABBREV_TAC `P = nproduct {i:num | i < rr} qq` THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[NPRODUCT_EQ_0; FINITE_NUMSEG_LT;
     IN_ELIM_THM; NOT_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(N:num,P)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_NUMSEG_LT;
     IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:num->num. (?x. !i. i IN {i:num | i < rr} ==> (x == a i)
    (mod qq i)) /\
                (!x y. (x == y) (mod P) <=> !i. i IN {i:num | i < rr} ==> (x
                  == y) (mod qq i))`
  MP_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "P" THEN MATCH_MP_TAC ML_IAC_RA90_CRT_FAMILY THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_AND_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONG_CHINESE_EQ; CONJ_ACI]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:num->num. ?y. y < N * P /\ coprime(y,N * P) /\
       (!i. i < rr ==> (y == (g:num->num) i EXP b i) (mod qq i)) /\ (y == 1)
         (mod N)`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    MESON_TAC[]] THEN
  X_GEN_TAC `b:num->num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:num` o BETA_RULE o SPEC `\i. (g:num->num) i
    EXP b i`) THEN
  MP_TAC(SPECL [`1`; `x0:num`] (MATCH_MP CHINESE_REMAINDER_USUAL (ASSUME
    `coprime(N:num,P)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `y = x1 MOD (N * P)` THEN
  SUBGOAL_THEN `((y:num) == x1) (mod (N * P))` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  EXISTS_TAC `y:num` THEN
  SUBGOAL_THEN `!i. i < rr ==> (y == (g:num->num) i EXP b i) (mod qq i)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `((y:num) == x0) (mod P)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`((y:num) == x1) (mod (N * P))`; `((x1:num) ==
       x0) (mod P)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x0:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(y:num,N * P)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`((y:num) == x1) (mod (N * P))`; `((x1:num) ==
       1) (mod N)`] THEN
      CONV_TAC NUMBER_RULE;
      EXPAND_TAC "P" THEN SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_NUMSEG_LT;
        IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime((g:num->num) i EXP b i,qq i)` MP_TAC THENL
       [ASM_SIMP_TAC[COPRIME_LEXP]; ALL_TAC] THEN
      SUBGOAL_THEN `((y:num) == (g:num->num) i EXP b i) (mod qq i)` MP_TAC
        THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`(g:num->num) i EXP b i`,`G:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[MOD_LT_EQ; MULT_EQ_0]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`((y:num) == x1) (mod (N * P))`; `((x1:num) == 1)
    (mod N)`] THEN
  CONV_TAC NUMBER_RULE);;

(* ra90_level_facts: iaavoid.ml, class K. *)

let ML_IAC_RA90_LEVEL_FACTS = prove
 (`!N (Tp:num->bool) (Q:num->bool).
     FINITE Tp /\ FINITE Q /\ (!t. t IN Tp ==> prime t) /\ (!q. q IN Q ==>
       prime q) /\
     nproduct Tp I divides N /\ coprime(nproduct Tp I,N DIV nproduct Tp I) /\
     (!q. q IN Q ==> coprime(q,N)) /\ ~(N = 0)
     ==> ~(N * nproduct Q I = 0) /\ ~(nproduct Tp I = 0) /\
         nproduct Tp I * ((N * nproduct Q I) DIV nproduct Tp I) = N *
           nproduct Q I /\
         coprime(nproduct Tp I,(N * nproduct Q I) DIV nproduct Tp I) /\
         (!q. q IN Q ==> q divides (N * nproduct Q I) DIV nproduct Tp I) /\
         (!t. t IN Tp ==> t divides nproduct Tp I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(s:num->bool) x. FINITE s /\ x IN s ==> x divides nproduct s
    I` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`I:num->num`; `s:num->bool`;
     `x:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct Tp I = 0) /\ ~(nproduct Q I = 0)` STRIP_ASSUME_TAC
    THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; I_THM] THEN CONJ_TAC THEN
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC PRIME_0 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> try
    fst(dest_const(rator(rator(concl th)))) = "num_divides"
                                          with Failure _ -> false)) THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC)
    THEN
  SUBGOAL_THEN `(nproduct Tp I * n1) DIV nproduct Tp I = n1 /\
                ((nproduct Tp I * n1) * nproduct Q I) DIV nproduct Tp I = n1
                  * nproduct Q I`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(nproduct Tp I * n1) DIV nproduct Tp I
    = n1`]) THEN
  SUBGOAL_THEN `!(t:num) (q:num). t IN Tp /\ q IN Q ==>
    coprime(t,q) /\ coprime(q,t)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==>
     a /\ b`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[COPRIME_SYM]] THEN
    MATCH_MP_TAC COPRIME_DIVISORS THEN MAP_EVERY EXISTS_TAC [`q:num`;
      `nproduct Tp I * n1`] THEN
    ASM_SIMP_TAC[DIVIDES_REFL] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; MULT_ASSOC] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_RMUL] THEN ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ;
     I_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM divides] THEN MATCH_MP_TAC
      DIVIDES_LMUL THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM divides] THEN ASM_SIMP_TAC[]]);;

(* ra90_class_imp: iaavoid.ml, class K. *)

let ML_IAC_RA90_CLASS_IMP = prove
 (`!p q e m (dl:num->num) a a' h d L.
     q divides L /\ ~(L = 0) /\
     (!x y. coprime(x,q) /\ coprime(y,q)
            ==> (dl x MOD p EXP e = dl y MOD p EXP e <=> (x EXP m == y EXP m)
              (mod q))) /\
     (!x c. coprime(x,q) /\ coprime(c,p) /\ (x EXP c == 1) (mod q) ==> (x EXP
       m == 1) (mod q)) /\
     coprime(a,q) /\ coprime(a',q) /\ coprime(h,q) /\
     (?c. coprime(c,p) /\ (h EXP c == 1) (mod q)) /\ (d == 1) (mod q) /\
     a = (h * ((d * a') MOD L)) MOD L
     ==> dl a MOD p EXP e = dl a' MOD p EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((a:num) == h * d * a') (mod L)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a:num`
     then SUBST1_TAC th
                            else failwith "a") THEN
    REWRITE_TAC[CONG; MOD_MOD_REFL; MOD_MULT_RMOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `((a:num) == h * a') (mod q)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`((a:num) == h * d * a') (mod L)`; `(q:num)
     divides L`; `((d:num) == 1) (mod q)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `a:num` then
    ALL_TAC
                          else failwith "a") THEN
  SUBGOAL_THEN `((h:num) EXP m == 1) (mod q)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `c:num` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((a:num) EXP m == h EXP m * a' EXP m) (mod q)` ASSUME_TAC
    THENL
   [REWRITE_TAC[GSYM MULT_EXP] THEN MATCH_MP_TAC CONG_EXP THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`((a:num) EXP m == h EXP m * a' EXP m) (mod q)`;
    `((h:num) EXP m == 1) (mod q)`] THEN
  CONV_TAC NUMBER_RULE);;

(* ra90_class_rev: iaavoid.ml, class K. *)

let ML_IAC_RA90_CLASS_REV = prove
 (`!p TT K L (Tp:num->bool) (Q:num->bool) a a'.
     ~(L = 0) /\ L = TT * K /\ coprime(TT,K) /\
     (!t. t IN Tp ==> t divides TT) /\ (!q. q IN Q ==> q divides K) /\
     a < L /\ a' < L /\ coprime(a,L) /\ coprime(a',L) /\
     (!q. q IN Q ==> ?c. coprime(c,p) /\ (a EXP c == a' EXP c) (mod q))
     ==> ?h d. h < L /\ coprime(h,L) /\
               (!v. v IN Tp UNION Q ==> ?c. coprime(c,p) /\ (h EXP c == 1)
                 (mod v)) /\
               d < L /\ coprime(d,L) /\ (d == 1) (mod K) /\
               a = (h * ((d * a') MOD L)) MOD L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `L:num` then
    SUBST_ALL_TAC th
                          else failwith "L") THEN
  SUBGOAL_THEN `coprime(a':num,TT) /\ coprime(a:num,TT)` STRIP_ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`a:num`; `TT:num`; `K:num`] COPRIME_RMUL) THEN
    MP_TAC(ISPECL [`a':num`; `TT:num`; `K:num`] COPRIME_RMUL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a':num`; `a:num`; `TT:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num`) THEN
  MP_TAC(SPECL [`TT:num`; `K:num`; `w:num`; `1`] CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d0:num` STRIP_ASSUME_TAC)
    THEN
  ABBREV_TAC `d = (d0:num) MOD (TT * K)` THEN
  SUBGOAL_THEN `((d:num) == d0) (mod (TT * K))` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `((d:num) == 1) (mod K) /\ ((d * a':num) == a) (mod TT)`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`((d:num) == d0) (mod (TT * K))`; `((d0:num) == w)
     (mod TT)`;
                           `((d0:num) == 1) (mod K)`; `((a':num) * w == a)
                             (mod TT)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,TT * K)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`((d * a':num) == a) (mod TT)`;
       `coprime(a:num,TT)`] THEN
      CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `((d:num) == 1) (mod K)` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  ABBREV_TAC `x = ((d:num) * a') MOD (TT * K)` THEN
  SUBGOAL_THEN `((x:num) == d * a') (mod (TT * K))` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(x:num,TT * K)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`((x:num) == d * a') (mod (TT * K))`;
     `coprime(d:num,TT * K)`;
                           `coprime(a':num,TT * K)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `a:num`; `TT * K:num`] CONG_SOLVE_UNIQUE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC [`h:num`; `d:num`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((h:num) == 1) (mod TT)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`((x:num) * h == a) (mod (TT * K))`; `((x:num) ==
     d * a') (mod (TT * K))`;
                           `((d * a':num) == a) (mod TT)`;
                             `coprime(a:num,TT)`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`((x:num) * h == a) (mod (TT * K))`;
     `coprime(a:num,TT * K)`] THEN
    CONV_TAC NUMBER_RULE;
    REWRITE_TAC[IN_UNION] THEN X_GEN_TAC `v:num` THEN STRIP_TAC THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1; COPRIME_1] THEN
      SUBGOAL_THEN `(v:num) divides TT` MP_TAC THENL [ASM_SIMP_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `((h:num) == 1) (mod TT)` THEN CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `(v:num) divides K` ASSUME_TAC THENL [ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `((a':num) * h == a) (mod v)` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`((x:num) * h == a) (mod (TT * K))`; `((x:num)
         == d * a') (mod (TT * K))`;
                               `((d:num) == 1) (mod K)`; `(v:num) divides K`]
                                 THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `coprime((a':num) EXP c,v)` ASSUME_TAC THENL
       [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
        MAP_EVERY UNDISCH_TAC [`coprime(a':num,TT * K)`; `(v:num) divides K`]
          THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `((a':num) EXP c * h EXP c == a EXP c) (mod v)` ASSUME_TAC
        THENL
       [REWRITE_TAC[GSYM MULT_EXP] THEN MATCH_MP_TAC CONG_EXP THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`((a':num) EXP c * h EXP c == a EXP c) (mod v)`;
                             `((a:num) EXP c == a' EXP c) (mod v)`;
                               `coprime((a':num) EXP c,v)`] THEN
      SPEC_TAC(`(a:num) EXP c`,`A:num`) THEN SPEC_TAC(`(a':num) EXP
        c`,`B:num`) THEN
      SPEC_TAC(`(h:num) EXP c`,`H:num`) THEN CONV_TAC NUMBER_RULE];
    EXPAND_TAC "d" THEN ASM_REWRITE_TAC[MOD_LT_EQ];
    SUBGOAL_THEN `(h * x) MOD (TT * K) = a MOD (TT * K)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CONG] THEN UNDISCH_TAC `((x:num) * h == a) (mod (TT *
       K))` THEN
      CONV_TAC NUMBER_RULE;
      ASM_SIMP_TAC[MOD_LT]]]);;

(* ra91_class_iff_num: iaavoid.ml, class K. *)

let ML_IAC_RA91_CLASS_IFF_NUM = prove
 (`!p N (Tp:num->bool) (Q:num->bool) rr (qq:num->num) (e:num->num)
   (m:num->num)
    (DL:num->num->num) a a'.
     FINITE Tp /\ (!t. t IN Tp ==> prime t) /\ Q = IMAGE qq {i | i < rr} /\
     (!i. i < rr ==> prime(qq i)) /\
     nproduct Tp I divides N /\ coprime(nproduct Tp I,N DIV nproduct Tp I) /\
     (!q. q IN Q ==> coprime(q,N)) /\ ~(N = 0) /\
     (!i. i < rr ==> coprime(p,m i)) /\
     (!i x y. i < rr /\ coprime(x,qq i) /\ coprime(y,qq i)
              ==> (DL i x MOD p EXP e i = DL i y MOD p EXP e i <=>
                   (x EXP m i == y EXP m i) (mod qq i))) /\
     (!i x c. i < rr /\ coprime(x,qq i) /\ coprime(c,p) /\ (x EXP c == 1)
       (mod qq i)
              ==> (x EXP m i == 1) (mod qq i)) /\
     a < N * nproduct Q I /\ a' < N * nproduct Q I /\
     coprime(a,N * nproduct Q I) /\ coprime(a',N * nproduct Q I)
     ==> ((!i. i < rr ==> DL i a MOD p EXP e i = DL i a' MOD p EXP e i) <=>
          ?h d. h < N * nproduct Q I /\ coprime(h,N * nproduct Q I) /\
                (!v. v IN Tp UNION Q ==> ?c. coprime(c,p) /\ (h EXP c == 1)
                  (mod v)) /\
                d < N * nproduct Q I /\ coprime(d,N * nproduct Q I) /\
                (d == 1) (mod ((N * nproduct Q I) DIV nproduct Tp I)) /\
                a = (h * ((d * a') MOD (N * nproduct Q I))) MOD (N * nproduct
                  Q I))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = N * nproduct (Q:num->bool) I` THEN
  ABBREV_TAC `TT = nproduct (Tp:num->bool) I` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q) /\
                (!i. i < rr ==> (qq:num->num) i IN Q) /\
                (!q. q IN Q ==> ?i. i < rr /\ q = (qq:num->num) i)`
                  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `Q:num->bool`
     then SUBST1_TAC th
                          else failwith "Q") THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_IMAGE;
      IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th)
    = `Q:num->bool`)) THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`]
    ML_IAC_RA90_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `KK = L DIV TT` THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `TT:num`; `KK:num`; `L:num`; `Tp:num->bool`;
      `Q:num->bool`;
                  `a:num`; `a':num`] ML_IAC_RA90_CLASS_REV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?i. i < rr /\ q = (qq:num->num) i` (X_CHOOSE_THEN `i:num`
        STRIP_ASSUME_TAC) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `q =
        (qq:num->num) i`)) THEN
      EXISTS_TAC `(m:num->num) i` THEN
      CONJ_TAC THENL [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(qq:num->num) i divides KK` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `coprime(a:num,(qq:num->num) i) /\ coprime(a':num,qq i)`
        STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`coprime(a:num,L)`; `coprime(a':num,L)`;
         `(qq:num->num) i divides KK`;
                               `(TT:num) * KK = L`] THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `a:num`; `a':num`] o
                  check (fun th -> try is_iff(rand(snd(strip_forall(concl
                    th)))) with _ -> false)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ACCEPT_TAC(MP (SPEC `i:num` (ASSUME `!i. i < rr ==>
          (DL:num->num->num) i a MOD p EXP (e:num->num) i =
                                                       DL i a' MOD p EXP e
                                                         i`)) (ASSUME
                                                           `(i:num) < rr`))];
      DISCH_THEN ACCEPT_TAC];
    STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(qq:num->num) i divides KK` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?c. coprime(c,p) /\ ((h:num) EXP c == 1) (mod
      ((qq:num->num) i))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(qq:num->num) i` o
        check (fun th -> can (find_term ((=)
          `(UNION):(num->bool)->(num->bool)->num->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x y. coprime(x,qq i) /\ coprime(y,qq i)
             ==> ((DL:num->num->num) i x MOD p EXP e i = DL i y MOD p EXP e i
               <=>
                  (x EXP m i == y EXP m i) (mod qq i))) /\
      (!x c. coprime(x,(qq:num->num) i) /\ coprime(c,p) /\ (x EXP c == 1)
        (mod qq i)
             ==> (x EXP (m:num->num) i == 1) (mod qq i))` STRIP_ASSUME_TAC
               THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `x:num`;
         `y:num`] o
          check (fun th -> try is_iff(rand(snd(strip_forall(concl th)))) with
            _ -> false)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `x:num`;
          `c:num`] o
          check (fun th -> try length(fst(strip_forall(concl th))) = 3 &&
                             not(is_iff(rand(snd(strip_forall(concl th)))))
                               with _ -> false)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(qq:num->num) i divides L /\ coprime(a:num,qq i) /\
      coprime(a':num,qq i) /\
                  coprime(h:num,qq i) /\ ((d:num) == 1) (mod qq i)`
                    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(a:num,L)`; `coprime(a':num,L)`;
       `coprime(h:num,L)`;
                             `((d:num) == 1) (mod KK)`; `(qq:num->num) i
                               divides KK`; `(TT:num) * KK = L`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC ML_IAC_RA90_CLASS_IMP THEN
    MAP_EVERY EXISTS_TAC [`(qq:num->num) i`; `(m:num->num) i`; `h:num`;
      `d:num`; `L:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ra91_gb_facts: iaavoid.ml, class K. *)

let ML_IAC_RA91_GB_FACTS = prove
 (`!p N rr (qq:num->num) (e:num->num) (m:num->num) (g:num->num)
   (DL:num->num->num)
    (gn:(num->num)->num) L.
     ~(L = 0) /\
     (!x y. (x == y) (mod L) <=> (!i. i < rr ==> (x == y) (mod qq i)) /\ (x
       == y) (mod N)) /\
     (!b. gn b < L) /\ (!b i. i < rr ==> (gn b == g i EXP b i) (mod qq i)) /\
     (!b. (gn b == 1) (mod N)) /\
     (!i. i < rr ==> ~(m i = 0)) /\ (!i. i < rr ==> qq i - 1 = p EXP e i * m
       i) /\
     (!i x y. i < rr /\ (x == y) (mod qq i) ==> DL i x = DL i y) /\
     (!i k. i < rr /\ k < qq i - 1 ==> DL i (g i EXP k) = k)
     ==> (!b i. i < rr /\ b i < p EXP e i ==> DL i (gn b) MOD p EXP e i = b
       i) /\
         (!b x. x < rr ==> gn (\i. if i = x then b i + 1 else b i) =
                           (gn (\i. if i = x then 1 else 0) * gn b) MOD L) /\
         gn (\i. 0) = 1 MOD L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (!i. i < rr ==> (z MOD L == z) (mod (qq:num->num) i)) /\
    (z MOD L == z) (mod N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(check (fun th ->
      is_iff(snd(strip_forall(concl th)))) th)]) THEN
    REWRITE_TAC[CONG_LMOD; CONG_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(DL:num->num->num) i (gn(b:num->num)) = DL i ((g:num->num)
      i EXP b i)` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:num->num) i < (qq:num->num) i - 1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p EXP
       (e:num->num) i` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(n:num) = n * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      SUBGOAL_THEN `~((m:num->num) i = 0)` MP_TAC THENL [ASM_SIMP_TAC[];
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(DL:num->num->num) i ((g:num->num) i EXP b i) = b i`
      SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT];
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `y = ((gn:(num->num)->num) (\i. if i = x then 1 else 0) * gn
      b) MOD L` THEN
    SUBGOAL_THEN `(y:num) < L` ASSUME_TAC THENL [EXPAND_TAC "y" THEN
      ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(gn:(num->num)->num) (\i. if i = x then b i + 1 else b i)
      MOD L = y MOD L` MP_TAC THENL
     [REWRITE_TAC[GSYM CONG] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
        is_iff(snd(strip_forall(concl th)))) th]) THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(g:num->num) i EXP (if i = x then b i + 1 else b i) =
                      g i EXP (if i = x then 1 else 0) * g i EXP b i`
                        ASSUME_TAC THENL
         [COND_CASES_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1; EXP; MULT_CLAUSES;
           MULT_AC]; ALL_TAC] THEN
        MP_TAC(MP (BETA_RULE(SPECL [`\i. if i = x then (b:num->num) i + 1
          else b i`; `i:num`]
          (ASSUME `!b i. i < rr ==> ((gn:(num->num)->num) b == (g:num->num) i
            EXP b i) (mod qq i)`))) (ASSUME `(i:num) < rr`)) THEN
        MP_TAC(MP (BETA_RULE(SPECL [`(\i:num. if i = (x:num) then 1 else
          0):num->num`; `i:num`]
          (ASSUME `!b i. i < rr ==> ((gn:(num->num)->num) b == (g:num->num) i
            EXP b i) (mod qq i)`))) (ASSUME `(i:num) < rr`)) THEN
        MP_TAC(MP (SPECL [`b:num->num`; `i:num`]
          (ASSUME `!b i. i < rr ==> ((gn:(num->num)->num) b == (g:num->num) i
            EXP b i) (mod qq i)`)) (ASSUME `(i:num) < rr`)) THEN
        MP_TAC(MP (SPEC `i:num` (CONJUNCT1(SPEC `(gn:(num->num)->num) (\i. if
          i = x then 1 else 0) * gn b`
          (ASSUME `!z. (!i. i < rr ==> (z MOD L == z) (mod (qq:num->num) i))
            /\ (z MOD L == z) (mod N)`)))) (ASSUME `(i:num) < rr`)) THEN
        REWRITE_TAC[ASSUME `((gn:(num->num)->num) (\i. if i = x then 1 else
          0) * gn b) MOD L = y`;
          ASSUME `(g:num->num) i EXP (if i = x then b i + 1 else b i) =
                  g i EXP (if i = x then 1 else 0) * g i EXP b i`] THEN
        CONV_TAC NUMBER_RULE;
        MP_TAC(CONJUNCT2(SPEC `(gn:(num->num)->num) (\i. if i = x then 1 else
          0) * gn b`
          (ASSUME `!z. (!i. i < rr ==> (z MOD L == z) (mod (qq:num->num) i))
            /\ (z MOD L == z) (mod N)`))) THEN
        REWRITE_TAC[ASSUME `((gn:(num->num)->num) (\i. if i = x then 1 else
          0) * gn b) MOD L = y`] THEN
        MP_TAC(SPEC `(\i:num. if i = (x:num) then 1 else 0):num->num` (ASSUME
          `!b. ((gn:(num->num)->num) b == 1) (mod N)`)) THEN
        MP_TAC(SPEC `b:num->num` (ASSUME `!b. ((gn:(num->num)->num) b == 1)
          (mod N)`)) THEN
        MP_TAC(SPEC `\i. if i = x then (b:num->num) i + 1 else b i`
          (ASSUME `!b. ((gn:(num->num)->num) b == 1) (mod N)`)) THEN
        CONV_TAC NUMBER_RULE];
      ASM_SIMP_TAC[MOD_LT]];
    SUBGOAL_THEN `((gn:(num->num)->num) (\i. 0) == 1) (mod L)` MP_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
       is_iff(snd(strip_forall(concl th)))) th]) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(MP (BETA_RULE(SPECL [`(\i:num. 0):num->num`; `i:num`]
          (ASSUME `!b i. i < rr ==> ((gn:(num->num)->num) b == (g:num->num) i
            EXP b i) (mod qq i)`))) (ASSUME `(i:num) < rr`)) THEN
      REWRITE_TAC[EXP];
      REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT]]]);;

(* ra92_rep0: iaavoid.ml, class K. *)

let ML_IAC_RA92_REP0 = prove
 (`!(R:A ring) (D0:A->bool) (H:A->bool) (D:A->bool) (cl0:A->B) (u:A).
     (!u. u IN group_carrier(unit_group R)
          ==> ?!d. d IN D0 /\
                   group_mul (unit_group R) u (group_inv (unit_group R) d) IN
                     H) /\
     D0 SUBSET group_carrier(unit_group R) /\ ring_1 R IN D /\
     (!u u'. u IN group_carrier(unit_group R) /\ u' IN
       group_carrier(unit_group R)
             ==> (cl0 u = cl0 u' <=>
                  ?hh dd. hh IN H /\ dd IN D /\ u = ring_mul R hh (ring_mul R
                    dd u'))) /\
     u IN group_carrier(unit_group R)
     ==> (@d. d IN D0 /\
              group_mul (unit_group R) u (group_inv (unit_group R) d) IN H)
                IN D0 /\
         group_mul (unit_group R) u
          (group_inv (unit_group R)
            (@d. d IN D0 /\
                 group_mul (unit_group R) u (group_inv (unit_group R) d) IN
                   H)) IN H /\
         cl0 (@d. d IN D0 /\
                  group_mul (unit_group R) u (group_inv (unit_group R) d) IN
                    H) = cl0 u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d0 = @d. (d:A) IN D0 /\
                       group_mul (unit_group R) u (group_inv (unit_group R)
                         d) IN H` THEN
  SUBGOAL_THEN `(d0:A) IN D0 /\
                group_mul (unit_group R) u (group_inv (unit_group R) d0) IN H`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN CONV_TAC SELECT_CONV THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(d0:A) IN group_carrier(unit_group R)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_SYM THEN
  MP_TAC(SPECL [`u:A`; `d0:A`] (ASSUME
   `!u u'. u IN group_carrier(unit_group R) /\ u' IN group_carrier(unit_group
     R)
           ==> ((cl0:A->B) u = cl0 u' <=>
                ?hh dd. hh IN H /\ dd IN D /\ u = ring_mul R hh (ring_mul R
                  dd u'))`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (unit_group R) u (group_inv (unit_group R) d0):A`; `ring_1
     R:A`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    REWRITE_TAC[UNIT_GROUP] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier R /\ (d0:A) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
    RING_MUL_RID]);;

(* ra96_twu_pow: iaavoid.ml, class K. *)

let ML_IAC_RA96_TWU_POW = prove
 (`!p L (Tp:num->bool) (Q:num->bool) rr (qq:num->num) (e:num->num)
   (m:num->num) N
    (a:num) (i:num).
     ~(L = 0) /\ a < L /\ coprime(a,L) /\ N divides L /\
     (!t. t IN Tp ==> t divides N) /\
     Q = IMAGE qq {j | j < rr} /\ (!j. j < rr ==> qq j divides L) /\
     i < rr /\ prime(qq i) /\ qq i - 1 = p EXP e i * m i /\ coprime(p,m i) /\
     (!j. j < rr /\ ~(j = i) ==> (a == 1) (mod qq j)) /\ (a == 1) (mod N)
     ==> ring_pow (integer_mod_ring L) (&a) (p EXP e i) IN
         cohcarrier_tw_units p L (Tp UNION Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM; IN_UNION] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MATCH_MP_TAC RING_UNIT_POW THEN
    MP_TAC(SPEC `&a:int` (CONJUNCT1(MATCH_MP ML_IAC_RA90_UNIT_VIEW (ASSUME
      `~(L =
      0)`)))) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `(m:num->num) i` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:num) divides L /\
                ((a:num) EXP (p EXP (e:num->num) i * (m:num->num) i) == 1)
                  (mod v)`
   STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC o check (is_disj o concl)) THENL
     [SUBGOAL_THEN `(v:num) divides N` ASSUME_TAC THENL [ASM_SIMP_TAC[];
       ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC CONG_TRANS THEN
      EXISTS_TAC `1 EXP (p EXP (e:num->num) i * (m:num->num) i)` THEN
        CONJ_TAC THENL
       [MATCH_MP_TAC CONG_EXP THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
        EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[EXP_ONE; CONG_REFL]];
      UNDISCH_TAC `(v:num) IN Q` THEN ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM]
        THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        ASSUME_TAC)) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `j:num = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MP_TAC(SPECL [`a:num`; `(qq:num->num) i`] FERMAT_LITTLE) THEN
        ASM_SIMP_TAC[PHI_PRIME] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC(NUMBER_RULE
         `!a l q:num. coprime(a,l) /\ q divides l ==> coprime(a,q)`) THEN
        EXISTS_TAC `L:num` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC CONG_TRANS THEN
        EXISTS_TAC `1 EXP (p EXP (e:num->num) i * (m:num->num) i)` THEN
          CONJ_TAC THENL
         [MATCH_MP_TAC CONG_EXP THEN ASM_SIMP_TAC[];
          REWRITE_TAC[EXP_ONE; CONG_REFL]]]];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_POW; INT_OF_NUM_REM;
              GSYM num_congruent] THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `((a:num) EXP (p EXP (e:num->num) i)) EXP (m:num->num) i` THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC CONG_EXP THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
    ASM_REWRITE_TAC[EXP_EXP]]);;

(* ra96_divides_nprod: iaavoid.ml, class K. *)

let ML_IAC_RA96_DIVIDES_NPROD = prove
 (`!(s:num->bool) x. FINITE s /\ x IN s ==> x divides nproduct s I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP INSERT_DELETE th)])
    THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE; I_THM] THEN
  REWRITE_TAC[NUMBER_RULE `!x y:num. x divides x * y`]);;

(* ra91_class_iff_int: iaavoid.ml, class K. *)

let ML_IAC_RA91_CLASS_IFF_INT = prove
 (`!p L (Tp:num->bool) (Q:num->bool) (a:num) (a':num).
     ~(L = 0)
     ==> ((?hh dd. hh IN cohcarrier_tw_units p L (Tp UNION Q) /\
                   dd IN cohcarrier_tw_diamonds_at L Tp /\
                   (&a:int) = ring_mul (integer_mod_ring L) hh
                                (ring_mul (integer_mod_ring L) dd (&a'))) <=>
          ?h d. h < L /\ coprime(h,L) /\
                (!v. v IN Tp UNION Q ==> ?c. coprime(c,p) /\ (h EXP c == 1)
                  (mod v)) /\
                d < L /\ coprime(d,L) /\
                (d == 1) (mod (L DIV nproduct Tp I)) /\
                a = (h * ((d * a') MOD L)) MOD L)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ML_IAC_RA90_UNIT_VIEW) THEN
  REWRITE_TAC[cohcarrier_tw_units; cohcarrier_tw_diamonds_at; IN_ELIM_THM]
    THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `hh:int` (X_CHOOSE_THEN `dd:int`
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) ASSUME_TAC)
        (CONJUNCTS_THEN2
          (CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)
            ASSUME_TAC)
          ASSUME_TAC)))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `hh:int`))
      THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `dd:int`))
      THEN
    MAP_EVERY EXISTS_TAC [`h:num`; `d:num`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_POW; GSYM num_congruent]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                            lhs(concl th) = `&a:int`)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`&h:int`; `&d:int`] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent; INT_OF_NUM_EQ;
      UNWIND_THM1]]);;

(* ra99_classes3: iaavoid.ml, class K. *)

let ML_IAC_RA99_CLASSES3 = prove
 (`!(p:num) N (Tp:num->bool) (Q:num->bool) rr (qq:num->num) (e:num->num)
   (m:num->num)
    (g:num->num) (D0:int->bool) (E:(num->num)->bool) L.
     L = cohcarrier_tw_level N Q /\
     FINITE Tp /\ (!t. t IN Tp ==> prime t) /\ Q = IMAGE qq {i | i < rr} /\
     (!i. i < rr ==> prime(qq i)) /\
     (!i j. i < rr /\ j < rr /\ qq i = qq j ==> i = j) /\
     nproduct Tp I divides N /\ coprime(nproduct Tp I,N DIV nproduct Tp I) /\
     (!q. q IN Q ==> coprime(q,N)) /\ ~(N = 0) /\
     (!i. i < rr ==> qq i - 1 = p EXP e i * m i) /\
     (!i. i < rr ==> coprime(p,m i)) /\
     (!i. i < rr ==> order (qq i) (g i) = qq i - 1) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring L))
          ==> ?!d. d IN D0 /\
                   group_mul (unit_group(integer_mod_ring L)) u
                    (group_inv (unit_group(integer_mod_ring L)) d) IN
                   cohcarrier_tw_units p L (Tp UNION Q)) /\
     D0 SUBSET group_carrier(unit_group(integer_mod_ring L)) /\
     E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\ (!i. ~(i < rr)
       ==> be i = 0)}
     ==> FINITE E /\
         cohcarrier_tw_diamonds_at L Tp SUBSET
           group_carrier(unit_group(integer_mod_ring L)) /\
         ?(cl0:int->num->num) (rep0:(num->num)->int) (gb:(num->num)->int).
           (!u. u IN group_carrier(unit_group(integer_mod_ring L)) ==> cl0 u
             IN E) /\
           (!u u'. u IN group_carrier(unit_group(integer_mod_ring L)) /\
                   u' IN group_carrier(unit_group(integer_mod_ring L))
                   ==> (cl0 u = cl0 u' <=>
                        ?hh dd. hh IN cohcarrier_tw_units p L (Tp UNION Q) /\
                                dd IN cohcarrier_tw_diamonds_at L Tp /\
                                u = ring_mul (integer_mod_ring L) hh
                                     (ring_mul (integer_mod_ring L) dd u')))
                                       /\
           (!be. be IN E ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) /\
           (!b. gb b IN group_carrier(unit_group(integer_mod_ring L))) /\
           (!b. gb b IN cohcarrier_tw_diamonds_at L Q) /\
           (!be. be IN E ==> cl0 (gb be) = be) /\
           (!be. be IN E
                 ==> group_mul (unit_group(integer_mod_ring L)) (gb be)
                      (group_inv (unit_group(integer_mod_ring L)) (rep0 be))
                        IN
                     cohcarrier_tw_units p L (Tp UNION Q)) /\
           (!b x. x < rr
                  ==> gb (\i:num. if i = x then b i + 1 else b i) =
                      ring_mul (integer_mod_ring L)
                       (gb ((\i:num. if i = x then 1 else 0):num->num)) (gb
                         b)) /\
           gb ((\i:num. 0):num->num) = ring_1 (integer_mod_ring L) /\
           (!i. i < rr
                ==> ring_pow (integer_mod_ring L) (gb (\j:num. if j = i then
                  1 else 0))
                     (p EXP e i) IN cohcarrier_tw_units p L (Tp UNION Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
                                        lhs(concl th) =
                                          `E:(num->num)->bool`)) THEN
  SUBGOAL_THEN `N * nproduct (Q:num->bool) I = L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cohcarrier_tw_level]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th)
    = `L:num`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
                                             lhs(concl th) = `Q:num->bool`))
                                               THEN
  SUBGOAL_THEN `!i. i < rr ==> (qq:num->num) i IN Q` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `Q:num->bool`
                          then REWRITE_TAC[GSYM th] else failwith "Q") THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < rr ==> coprime((qq:num->num) i,N)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i < rr ==> ~(p EXP (e:num->num) i = 0)) /\
                (!i. i < rr ==> ~((m:num->num) i = 0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(MATCH_MP PRIME_GE_2 (MP (SPEC `i:num`
      (ASSUME `!i. i < rr ==> prime((qq:num->num) i)`)) (ASSUME `(i:num) <
        rr`))) THEN
    MP_TAC(MP (SPEC `i:num` (ASSUME
      `!i. i < rr ==> (qq:num->num) i - 1 = p EXP (e:num->num) i *
        (m:num->num) i`))
      (ASSUME `(i:num) < rr`)) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < rr ==> coprime((g:num->num) i,qq i)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    REWRITE_TAC[MESON[ORDER_EQ_0] `!n a. coprime(n,a) <=> ~(order n a = 0)`]
      THEN
    REWRITE_TAC[MP (SPEC `i:num` (ASSUME
      `!i. i < rr ==> order ((qq:num->num) i) ((g:num->num) i) = qq i - 1`))
      (ASSUME `(i:num) < rr`)] THEN
    REWRITE_TAC[MP (SPEC `i:num` (ASSUME
      `!i. i < rr ==> (qq:num->num) i - 1 = p EXP (e:num->num) i *
        (m:num->num) i`))
      (ASSUME `(i:num) < rr`); MULT_EQ_0; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ?dl:num->num. i < rr ==>
      (!x. coprime(x,(qq:num->num) i)
           ==> dl x < qq i - 1 /\ (x == (g:num->num) i EXP dl x) (mod qq i))
             /\
      (!x y. (x == y) (mod qq i) ==> dl x = dl y) /\
      (!k. k < qq i - 1 ==> dl (g i EXP k) = k) /\
      (!x y. coprime(x,qq i) /\ coprime(y,qq i)
             ==> (dl x MOD p EXP (e:num->num) i = dl y MOD p EXP e i <=>
                  (x EXP (m:num->num) i == y EXP m i) (mod qq i))) /\
      (!x c. coprime(x,qq i) /\ coprime(c,p) /\ (x EXP c == 1) (mod qq i)
             ==> (x EXP m i == 1) (mod qq i))` MP_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `(i:num) < rr` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_IAC_RA90_DLOG THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `DL:num->num->num` (STRIP_ASSUME_TAC o
      REWRITE_RULE[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
        FORALL_AND_THM;
                   RIGHT_IMP_FORALL_THM; IMP_IMP]))] THEN
  MP_TAC(SPECL [`N:num`; `rr:num`; `qq:num->num`; `g:num->num`]
    ML_IAC_RA91_GB_NUM)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `gn:(num->num)->num`))) THEN
  MP_TAC(SPECL [`p:num`; `N:num`; `rr:num`; `qq:num->num`; `e:num->num`;
    `m:num->num`;
                `g:num->num`; `DL:num->num->num`; `gn:(num->num)->num`;
                  `L:num`]
               ML_IAC_RA91_GB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!u u'. u IN group_carrier(unit_group(integer_mod_ring L)) /\
           u' IN group_carrier(unit_group(integer_mod_ring L))
           ==> ((\i:num. if i < rr then (DL:num->num->num) i (num_of_int u)
             MOD
                                     p EXP (e:num->num) i else 0) =
                (\i:num. if i < rr then DL i (num_of_int u') MOD p EXP e i
                  else 0) <=>
                ?hh dd. hh IN cohcarrier_tw_units p L (Tp UNION Q) /\
                        dd IN cohcarrier_tw_diamonds_at L Tp /\
                        u = ring_mul (integer_mod_ring L) hh
                             (ring_mul (integer_mod_ring L) dd u'))`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[CONJUNCT1(MATCH_MP ML_IAC_RA90_UNIT_VIEW (ASSUME `~(L = 0)`))]
      THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `a':num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; FUN_EQ_THM] THEN
    REWRITE_TAC[MATCH_MP ML_IAC_RA91_CLASS_IFF_INT (ASSUME `~(L = 0)`)] THEN
    SUBGOAL_THEN
     `(!x. (if x < rr then (DL:num->num->num) x a MOD p EXP (e:num->num) x
       else 0) =
           (if x < rr then DL x a' MOD p EXP e x else 0)) <=>
      (!i. i < rr ==> DL i a MOD p EXP e i = DL i a' MOD p EXP e i)`
        SUBST1_TAC THENL
     [EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `rr:num`;
      `qq:num->num`;
                  `e:num->num`; `m:num->num`; `DL:num->num->num`; `a:num`;
                    `a':num`]
                 ML_IAC_RA91_CLASS_IFF_NUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
       ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 (integer_mod_ring L) IN cohcarrier_tw_diamonds_at L
    Tp` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM; UNIT_GROUP;
     RING_UNIT_1] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM; GSYM num_congruent]
      THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `L:num` THEN
    REWRITE_TAC[CONG_LMOD; CONG_REFL] THEN MATCH_MP_TAC DIVIDES_DIV_SELF THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `L:num`
                          then REWRITE_TAC[GSYM th] else failwith "L") THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. (&(gn (b:num->num)):int) IN
    group_carrier(unit_group(integer_mod_ring L))`
   ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CONJUNCT1(MATCH_MP ML_IAC_RA90_UNIT_VIEW (ASSUME
     `~(L =
     0)`))] THEN
    EXISTS_TAC `(gn:(num->num)->num) b` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!be. be IN {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                              (!i. ~(i < rr) ==> be i = 0)}
         ==> (\i. if i < rr then DL i (num_of_int (&(gn be))) MOD p EXP e i
           else 0) = be`
   ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; NUM_OF_INT_OF_NUM; FUN_EQ_THM] THEN REPEAT
     STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{f:num->num | IMAGE f {i | i < rr} SUBSET
                               UNIONS (IMAGE (\i. {n:num | n < p EXP e i}) {i
                                 | i < rr}) /\
                               {x | ~(f x = (\i:num. 0) x)} SUBSET {i | i <
                                 rr}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICTED_FUNSPACE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE; IN_UNIONS;
        EXISTS_IN_IMAGE] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_diamonds_at; SUBSET; IN_ELIM_THM] THEN
     MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\u:int. \i:num. if i < rr then DL i (num_of_int u) MOD p EXP e
    i else 0` THEN
  EXISTS_TAC `\be:num->num. @d:int. d IN D0 /\
                group_mul (unit_group(integer_mod_ring L)) (&(gn be))
                 (group_inv (unit_group(integer_mod_ring L)) d) IN
                cohcarrier_tw_units p L (Tp UNION Q)` THEN
  EXISTS_TAC `\b:num->num. (&(gn b):int)` THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
     ASM_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `be:num->num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring L`; `D0:int->bool`;
                   `cohcarrier_tw_units p L (Tp UNION Q)`;
                     `cohcarrier_tw_diamonds_at L Tp`;
                   `\u:int. \i:num. if i < rr then DL i (num_of_int u) MOD p
                     EXP e i else 0`;
                   `&(gn (be:num->num)):int`] ML_IAC_RA92_REP0) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
       ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
     CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o SPEC `b:num->num`);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(nproduct (Q:num->bool) I = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `N * nproduct (Q:num->bool) I = L` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `L DIV nproduct (Q:num->bool) I = N` SUBST1_TAC THENL
     [UNDISCH_TAC `N * nproduct (Q:num->bool) I = L` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC DIV_MULT THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM num_congruent] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `be:num->num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring L`; `D0:int->bool`;
                   `cohcarrier_tw_units p L (Tp UNION Q)`;
                     `cohcarrier_tw_diamonds_at L Tp`;
                   `\u:int. \i:num. if i < rr then DL i (num_of_int u) MOD p
                     EXP e i else 0`;
                   `&(gn (be:num->num)):int`] ML_IAC_RA92_REP0) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT2(MATCH_MP ML_IAC_RA90_UNIT_VIEW (ASSUME `~(L = 0)`));
     INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `N divides L /\ nproduct (Q:num->bool) I divides L`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `N * nproduct (Q:num->bool) I = L` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:num. t IN Tp ==> t divides N` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `nproduct (Tp:num->bool) I` THEN
      ASM_SIMP_TAC[ML_IAC_RA96_DIVIDES_NPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < rr ==> (qq:num->num) j divides L` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `nproduct (Q:num->bool) I` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_IAC_RA96_DIVIDES_NPROD THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) =
       `Q:num->bool`
                            then REWRITE_TAC[GSYM th] else failwith "Q") THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < rr /\ j < rr /\ ~(j = i)
          ==> ((gn:(num->num)->num) (\k. if k = i then 1 else 0) == 1) (mod
            qq j)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((gn:(num->num)->num) (\k. if k = i then 1 else 0) ==
       (g:num->num) j EXP ((\k:num. if k = i then 1 else 0) j)) (mod qq j)`
     MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[EXP];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `L:num`; `Tp:num->bool`; `Q:num->bool`; `rr:num`;
    `qq:num->num`;
                `e:num->num`; `m:num->num`; `N:num`;
                `(gn:(num->num)->num) (\j. if j = i then 1 else 0)`; `i:num`]
               ML_IAC_RA96_TWU_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ra99_cl_decomp: iaavoid.ml, class K. *)

let ML_IAC_RA99_CL_DECOMP = prove
 (`!(R:int ring) (C:int->bool) (U:int->bool) (D:int->bool)
   (E:(num->num)->bool)
    (cl0:int->num->num) (gb:(num->num)->int).
     (!u. u IN C ==> cl0 u IN E) /\
     (!u u'. u IN C /\ u' IN C
             ==> (cl0 u = cl0 u' <=>
                  ?hh dd. hh IN U /\ dd IN D /\ u = ring_mul R hh (ring_mul R
                    dd u'))) /\
     (!be. be IN E ==> cl0 (gb be) = be) /\ (!b. gb b IN C)
     ==> !u. u IN C
             ==> ?hh dd be. hh IN U /\ dd IN D /\ be IN E /\
                            u = ring_mul R hh (ring_mul R dd (gb be))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:int`; `(gb:(num->num)->int) (cl0
    (u:int))`]) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ra107_qenum: iaavoid.ml, class K. *)

let ML_IAC_RA107_QENUM = prove
 (`!(Q:num->bool) (rr:num) (p:num).
     FINITE Q /\ CARD Q = rr /\ (!q. q IN Q ==> prime q) /\ prime p
     ==> ?(qq:num->num) (e:num->num) (m:num->num) (g:num->num).
           Q = IMAGE qq {i:num | i < rr} /\ (!i. i < rr ==> prime(qq i)) /\
           (!i j. i < rr /\ j < rr /\ qq i = qq j ==> i = j) /\
           (!i. i < rr ==> qq i - 1 = p EXP e i * m i) /\
           (!i. i < rr ==> coprime(p,m i)) /\
           (!i. i < rr ==> order (qq i) (g i) = qq i - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Q:num->bool`; `rr:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `qq:num->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Q = IMAGE (qq:num->num) {i:num | i < rr} /\
                (!i:num. i < rr ==> prime(qq i)) /\
                (!i j:num. i < rr /\ j < rr /\ qq i = qq j ==> i = j)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. ?mm:num. p EXP index p ((qq:num->num) i - 1) * mm =
    qq i - 1 /\
                                 (qq i - 1 = 0 \/ coprime(p,mm))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INDEX_DECOMPOSITION_PRIME THEN
     ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num->num`) THEN
  SUBGOAL_THEN `!i:num. ?x:num. i < rr ==> order ((qq:num->num) i) x = qq i -
    1` MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < rr` THEN
     ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `prime((qq:num->num) i)` ASSUME_TAC THENL [ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP PHI_PRIME th)]) THEN
    REWRITE_TAC[PRIMITIVE_ROOT_EXISTS] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE `2 <= (q:num) ==> q = 2
      \/ 3 <= q`) o
      MATCH_MP PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`(qq:num->num) i`; `1:num`] THEN
      ASM_REWRITE_TAC[EXP_1];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->num`) THEN
  MAP_EVERY EXISTS_TAC [`qq:num->num`; `\i:num. index p ((qq:num->num) i -
    1)`;
                        `m:num->num`; `g:num->num`] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 <= (qq:num->num) i` ASSUME_TAC THENL
    [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> can (find_term ((=)
    `index:num->num->num`)) (concl th))) THEN
  DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THENL
   [MATCH_MP_TAC(TAUT `F ==> q`) THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

(* ra107_tp: iaavoid.ml, class K. *)

let ML_IAC_RA107_TP = prove
 (`!(N:num) (Tp:num->bool).
     ~(N = 0) /\ (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides
       N))
     ==> FINITE Tp /\ nproduct Tp I divides N /\
         coprime(nproduct Tp I,N DIV nproduct Tp I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Tp:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides N}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:num->bool. FINITE s
                 ==> s SUBSET Tp
                     ==> nproduct s I divides N /\
                         (!l. prime l /\ l divides nproduct s I ==> l IN s)`
  (MP_TAC o SPEC `Tp:num->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NPRODUCT_CLAUSES; DIVIDES_1; DIVIDES_ONE; NOT_IN_EMPTY] THEN
    CONJ_TAC THENL [MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET; I_THM; IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `prime x /\ (x:num) divides N` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_PRIME_EQ] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(l:num) IN s` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
        THEN
      SUBGOAL_THEN `(l:num) = x` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ASM_MESON_TAC[]];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_DIVPROD o
        CONJ (ASSUME `prime(l:num)`)) THENL
       [DISJ1_TAC THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
        DISJ2_TAC THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[COPRIME_PRIME_EQ] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) IN Tp` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
    THEN
  SUBGOAL_THEN `(l * l) divides (nproduct Tp I * N DIV nproduct Tp I)` MP_TAC
    THENL
   [MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct Tp I * N DIV nproduct Tp I = N` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT] o
      check (fun th -> concl th = `nproduct Tp I divides N`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ASM_MESON_TAC[]]);;

(* ra107_qn: iaavoid.ml, class K. *)

let ML_IAC_RA107_QN = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (p:num)
   (n:num)
    (Q:num->bool) (N:num).
     tw_set qb k rb Sg p n Q /\
     (!l. prime l /\ l divides N * p
          ==> ideal_generated (ring_of_integers (subfield_generated qb
            {}))
                {ring_of_num qb l} IN Sg)
     ==> !q. q IN Q ==> coprime(q,N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set] THEN STRIP_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:num) IN Q`))) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:num) divides N * p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_RMUL]; ASM_MESON_TAC[]]);;

(* ra82_theta_carrier: iaavoid.ml, class K. *)

let ML_IAC_RA82_THETA_CARRIER = prove
 (`!(k:K ring) (thetabar:num+int->K) (Q:num->bool) (al:num->K).
     (!g. thetabar g IN ring_carrier k) /\ ia_tw_alpha k thetabar Q al
     ==> !g. ia_tw_theta thetabar Q al g IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ia_tw_theta; ia_tw_alpha] THEN
  STRIP_TAC THEN X_GEN_TAC `g:num+int` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[OUTL]);;

(* ra82_div_lower: iaavoid.ml, class K. *)

let ML_IAC_RA82_DIV_LOWER = prove
 (`!(N:num) (Tp:num->bool) (v0:num).
     ~(N = 0) /\
     (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
     v0 IN Tp
     ==> ~(N DIV v0 = 0) /\ N DIV v0 divides N /\
         (!v. v IN Tp DELETE v0 ==> prime v /\ v divides N DIV v0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime v0 /\ (v0:num) divides N` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(v0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `(v0:num) divides N` THEN GEN_REWRITE_TAC LAND_CONV [divides]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `((v0:num) * m) DIV v0 = m` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~((v0:num) * m = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN SIMP_TAC[];
    REWRITE_TAC[divides] THEN EXISTS_TAC `v0:num` THEN REWRITE_TAC[MULT_SYM];
    REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime v /\ v divides (v0:num) * m` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`v:num`; `v0:num`; `m:num`] PRIME_DIVPROD) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]]);;

(* ra80_span_avoid: iaavoid.ml, class K. *)

let ML_IAC_RA80_SPAN_AVOID = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (fl:B->R) (D:int->bool)
    (dm:int->S) (ps:int->S) u.
     module A (G,e) /\ ~(ring_1 r = ring_0 r) /\
     (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
     (!d. d IN D ==> dm d IN ring_carrier A /\ ps d IN ring_carrier A) /\
     (!d x. d IN D /\ x IN group_carrier G
            ==> fl(e (dm d) x) = fl x /\ e (ps d) x = x) /\
     u IN group_carrier G /\ fl u = ring_1 r
     ==> ~(u IN module_span A (G,e)
            {group_mul G (e (dm d) x) (group_inv G (e (ps d) x)) |
             d,x | d IN D /\ x IN group_carrier G})`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL;
    MODULE_1_SMUL; MODULE_MUL_SMUL] THEN
  SUBGOAL_THEN `fl(group_id(G:B group)) = ring_0(r:R ring)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`group_id(G:B group)`; `group_id(G:B
     group)`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_ADD_EQ_LEFT; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> fl(group_inv G x) = ring_neg (r:R ring) (fl(x:B))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `group_inv G (x:B)`] o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_ADD_EQ_0; GROUP_INV] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Z = {x | x IN group_carrier G /\
             !a. a IN ring_carrier A ==> fl((e:S->B->B) a x) = ring_0(r:R
               ring)}` THEN
  SUBGOAL_THEN `submodule (A:S ring) (G:B group,e:S->B->B) Z` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[submodule; subgroup_of; SUBSET;
     IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_NEG_0; RING_ADD_LZERO;
                 RING_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (A:S ring) a'
      a`) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d x a. d IN (D:int->bool) /\ x IN group_carrier G /\ a IN ring_carrier A
            ==> fl((e:S->B->B) a (group_mul G (e ((dm:int->S) d) x)
                     (group_inv G (e ((ps:int->S) d) x)))) = ring_0(r:R ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(dm:int->S) d IN ring_carrier A /\
      (e:S->B->B) a (e (dm d) (x:B)) IN group_carrier G /\
      e a x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `a IN ring_carrier (A:S ring)`)
       (CONJ (ASSUME `(dm:int->S) d IN ring_carrier A`)
             (ASSUME `x IN group_carrier (G:B group)`)))]) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_ADD_RNEG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`;
   `{group_mul G ((e:S->B->B) ((dm:int->S) d) x) (group_inv G (e ((ps:int->S)
     d) x)) |
     d,x | d IN (D:int->bool) /\ x IN group_carrier G}`; `Z:B->bool`]
   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `u:B`) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(A:S ring)`) THEN
  ASM_SIMP_TAC[RING_1]);;

(* ra80_coef_functional: iaavoid.ml, class K. *)

let ML_IAC_RA80_COEF_FUNCTIONAL = prove
 (`!(A:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (dm:int->S)
    (D0:int->bool) (b:B->bool) (w:int#B->B) (D:int->bool) d1 b1.
     module A (G,e) /\ ring_homomorphism (r,A) sc /\
     FINITE D0 /\ FINITE b /\ d1 IN D0 /\ b1 IN b /\
     (!z. z IN D0 CROSS b ==> w z IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (D0 CROSS b) c /\
                   (!z. z IN D0 CROSS b ==> c z IN ring_carrier r) /\
                   x = group_sum G (D0 CROSS b) (\z. e (sc (c z)) (w z))) /\
     (!d. d IN D
          ==> dm d IN ring_carrier A /\
              ?sg. (!d0. d0 IN D0 ==> sg d0 IN D0) /\
                   (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                             ==> d0 = d0') /\
                   (!d0 y. d0 IN D0 /\ y IN b
                           ==> e (dm d) (w(d0,y)) = w(sg d0,y)))
     ==> ?fl. (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
              (!x y. x IN group_carrier G /\ y IN group_carrier G
                     ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
              (!d x. d IN D /\ x IN group_carrier G ==> fl(e (dm d) x) = fl x)
                /\
              fl(w(d1,b1)) = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_1_SMUL; MODULE_0_SMUL] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (sc:R->S) c IN ring_carrier A) /\
    sc (ring_0 r) = ring_0 A /\ sc (ring_1 r) = ring_1 A`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:R ring,A:S ring) (sc:R->S)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
                 `(D0:int->bool) CROSS (b:B->bool)`; `w:int#B->B`]
    ML_IAC_RA80_COEF_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CO:B->int#B->R` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\x:B. ring_sum (r:R ring) (D0:int->bool)
            (\d0. (CO:B->int#B->R) x (d0,(b1:B)))` THEN
  BETA_TAC THEN REWRITE_TAC[RING_SUM] THEN
  REPEAT CONJ_TAC THENL
   [
   MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(CO:B->int#B->R) (group_mul G x y) =
      RESTRICTION ((D0:int->bool) CROSS (b:B->bool))
       (\z. ring_add (r:R ring) (CO x z) (CO y z))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION; RING_ADD] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (G:B group) ((D0:int->bool) CROSS (b:B->bool))
         (\z. (e:S->B->B) ((sc:R->S)
                (ring_add (r:R ring) ((CO:B->int#B->R) x z) (CO y z)))
              ((w:int#B->B) z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                     `sc:R->S`; `(D0:int->bool) CROSS (b:B->bool)`;
                     `w:int#B->B`; `(CO:B->int#B->R) x`; `(CO:B->int#B->R) y`]
        ML_IAC_RA80_SUM_ADD) THEN
      ASM_SIMP_TAC[FINITE_CROSS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:int->bool)
       (\d0. ring_add r ((CO:B->int#B->R) x (d0,(b1:B))) (CO y (d0,b1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[IN_CROSS]];
   MAP_EVERY X_GEN_TAC [`d:int`; `x:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(d:int) IN D`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `sg:int->int` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`D0:int->bool`; `sg:int->int`] SURJECTIVE_IFF_INJECTIVE)
      THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `ti:int->int`) THEN
    SUBGOAL_THEN `!d0. d0 IN D0 ==> (ti:int->int) (sg d0) = d0` ASSUME_TAC
      THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`A:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
      `sc:R->S`;
                   `D0:int->bool`; `b:B->bool`; `w:int#B->B`; `(dm:int->S) d`;
                   `sg:int->int`; `ti:int->int`; `(CO:B->int#B->R) x`]
      ML_IAC_RA80_REP_PERM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `(CO:B->int#B->R) ((e:S->B->B) ((dm:int->S) d) x) =
      RESTRICTION ((D0:int->bool) CROSS (b:B->bool))
       (\z. CO x ((ti:int->int) (FST z),SND z))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   IN_CROSS; FORALL_PAIR_THM] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:int->bool)
       (\d0. (CO:B->int#B->R) x ((ti:int->int) d0,(b1:B)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (IMAGE (sg:int->int) D0)
       (\d0. (CO:B->int#B->R) x ((ti:int->int) d0,(b1:B)))` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_DEF];
   SUBGOAL_THEN
     `(CO:B->int#B->R) ((w:int#B->B)(d1,b1)) =
      RESTRICTION ((D0:int->bool) CROSS (b:B->bool))
       (\z. if z = (d1,b1) then ring_1 (r:R ring) else ring_0 r)`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_CROSS];
        REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0;
          RING_1];
        TRANS_TAC EQ_TRANS
         `group_sum (G:B group) ((D0:int->bool) CROSS (b:B->bool))
           (\z. if z = ((d1:int),(b1:B)) then (w:int#B->B) z else group_id G)`
             THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:int#B` THEN DISCH_TAC
           THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[IN_CROSS];
          MATCH_MP_TAC GROUP_SUM_EQ_DELTA THEN ASM_SIMP_TAC[IN_CROSS]]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) (D0:int->bool)
       (\d0. if d0 = d1 then ring_1 r else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS;
       PAIR_EQ];
      ASM_SIMP_TAC[RING_SUM_DELTA_GEN; RING_1]]]);;

(* ra81_tw_free_functional: iaavoid.ml, class K. *)

let ML_IAC_RA81_TW_FREE_FUNCTIONAL = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (thetabar:num+int->K) (D0:int->bool) b (D:int->bool) d1 b1.
     ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> thetabar g IN ring_carrier k) /\
     cohcarrier_tw_free_basis r p N Tp Q S k alg thetabar D0 b /\
     D SUBSET
     group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
     d1 IN D0 /\ b1 IN b
     ==> ?fl. (!x. x IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k alg
                                                          thetabar))
                   ==> fl x IN ring_carrier r) /\
              (!x y. x IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k
                alg
                                                            thetabar)) /\
                     y IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k
                       alg
                                                            thetabar))
                     ==> fl(group_mul (FST(cohcarrier_tw_ml r p N Tp Q S k alg
                                                            thetabar)) x y) =
                         ring_add r (fl x) (fl y)) /\
              (!d x. d IN D /\
                     x IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k
                       alg
                                                            thetabar))
                     ==> fl(SND(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
                             (cohcarrier_ml_at_frac r (cohcarrier_tw_level N
                               Q)
                                S k alg thetabar (poly_var r (INR d))) x) =
                         fl x) /\
              fl(SND(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
                  (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg
                     thetabar (poly_var r (INR d1))) b1) = ring_1 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_free_basis; cohcarrier_tw_ml] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `H = cohcarrier_tw_units p L (Tp UNION Q)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `H subgroup_of unit_group(integer_mod_ring L)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `S:num->bool`; `k:K ring`; `alg:R->K`;
                 `thetabar:num+int->K`] ML_IAC_RA81_FRAC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
                 `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
                MODULE_COHCARRIER_ML_AT_GENS) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (cohcarrier_ml_at_ring (r:R ring) L S (k:K ring) alg thetabar)
     (FST(cohcarrier_ml_at r L H S k alg thetabar),
      SND(cohcarrier_ml_at r L H S k alg thetabar))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
   [MODULE_SMUL; MODULE_MUL_SMUL]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar
             (poly_const r c) IN
            ring_carrier(cohcarrier_ml_at_ring r L S k alg thetabar)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (r:R ring,cohcarrier_ml_at_ring r L S (k:K ring) alg thetabar)
       (cohcarrier_ml_at_frac r L S k alg thetabar o poly_const r)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) L S (k:K ring) alg thetabar`;
    `FST(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)`;
    `SND(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)`;
    `r:R ring`;
    `cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar o
     poly_const r`;
    `\d. cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar
          (poly_var r (INR d))`;
    `D0:int->bool`; `b:((int^2^2->R)#((num+int->num)->R)->bool)->bool`;
    `\z:int#((int^2^2->R)#((num+int->num)->R)->bool). SND(cohcarrier_ml_at
      (r:R
      ring) L H S (k:K ring) alg thetabar)
        (cohcarrier_ml_at_frac r L S k alg thetabar
          (poly_var r (INR (FST z)))) (SND z)`;
    `D:int->bool`; `d1:int`; `b1:(int^2^2->R)#((num+int->num)->R)->bool`]
      ML_IAC_RA80_COEF_FUNCTIONAL) THEN
  BETA_TAC THEN REWRITE_TAC[FST; SND; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`d0:int`; `y:(int^2^2->R)#((num+int->num)->R)->bool`]
      THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `d0 IN group_carrier(unit_group(integer_mod_ring L)) /\
      y IN group_carrier(FST(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg
                               thetabar))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[]];
    X_GEN_TAC `x:(int^2^2->R)#((num+int->num)->R)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(int^2^2->R)#((num+int->num)->R)->bool` o
      check (is_uexists o snd o dest_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!(P:(int#((int^2^2->R)#((num+int->num)->R)->bool)->R)->bool) Q
       (f1:(int#((int^2^2->R)#((num+int->num)->R)->bool)->R)->(int^2^2->R)#
           ((num+int->num)->R)->bool) f2 x.
        (!c. Q c ==> f1 c = f2 c)
        ==> (?!c. P c /\ Q c /\ x = f1 c) ==> (?!c. P c /\ Q c /\ x = f2 c)`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      ASM_MESON_TAC[])) THEN
    X_GEN_TAC `c:int#((int^2^2->R)#((num+int->num)->R)->bool)->R` THEN
      BETA_TAC
      THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN BETA_TAC THEN
    REWRITE_TAC[FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`d0:int`; `y:(int^2^2->R)#((num+int->num)->R)->bool`]
      THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:int#((int^2^2->R)#((num+int->num)->R)->bool)->R)(d0,y) IN
       ring_carrier
       r /\
      d0 IN group_carrier(unit_group(integer_mod_ring L)) /\
      y IN group_carrier(FST(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg
                               thetabar))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; IN_CROSS]; ASM_SIMP_TAC[]];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `d IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`; `H:int->bool`;
                   `D0:int->bool`; `d:int`] ML_IAC_RA80_COSET_PERM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:int->int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `sg:int->int` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ML_IAC_RA80_FREE_PERM THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]]]);;

(* ra80_free_coinv_zero: iaavoid.ml, class K. *)

let ML_IAC_RA80_FREE_COINV_ZERO = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (thetabar:num+int->K) (D0:int->bool) b (D:int->bool).
     ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> thetabar g IN ring_carrier k) /\
     cohcarrier_tw_free_basis r p N Tp Q S k alg thetabar D0 b /\
     D SUBSET
     group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
     group_carrier(FST(cohcarrier_tw_char_quotient r p N Tp Q S k alg thetabar
                         D (\d. ring_1 r))) =
     {group_id(FST(cohcarrier_tw_char_quotient r p N Tp Q S k alg thetabar
                     D (\d. ring_1 r)))}
     ==> group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)) =
         {group_id(FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fb")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")))))))) THEN
  ASM_CASES_TAC `?d1 (b1:((int^2^2->R)#((num+int->num)->R)->bool)). d1 IN
    (D0:int->bool) /\ b1 IN b` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d1:int` (X_CHOOSE_TAC
     `b1:((int^2^2->R)#((num+int->num)->R)->bool)`)) THEN
    MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`;
       `Q:num->bool`; `S:num->bool`; `k:K ring`; `alg:R->K`;
       `thetabar:num+int->K`; `D0:int->bool`;
         `b:((int^2^2->R)#((num+int->num)->R)->bool)->bool`; `D:int->bool`;
       `d1:int`; `b1:((int^2^2->R)#((num+int->num)->R)->bool)`]
         ML_IAC_RA81_TW_FREE_FUNCTIONAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `fl:((int^2^2->R)#((num+int->num)->R)->bool)->R`
      STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_tw_char_quotient;
      cohcarrier_tw_char_span; cohcarrier_tw_ml; cohcarrier_tw_free_basis])
        THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)) THEN
    RULE_ASSUM_TAC BETA_RULE THEN
    ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
    ABBREV_TAC `H = cohcarrier_tw_units p L (Tp UNION Q)` THEN
    SUBGOAL_THEN `H subgroup_of unit_group(integer_mod_ring L)` ASSUME_TAC
    THENL
     [EXPAND_TAC "H" THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `S:num->bool`; `k:K ring`;
                   `alg:R->K`; `thetabar:num+int->K`] ML_IAC_RA81_FRAC_FACTS)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one")))) THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
                   `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
                  MODULE_COHCARRIER_ML_AT_GENS) THEN
    ASM_REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module (cohcarrier_ml_at_ring (r:R ring) L S (k:K ring) alg thetabar)
       (FST(cohcarrier_ml_at r L H S k alg thetabar),
        SND(cohcarrier_ml_at r L H S k alg thetabar))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
     [MODULE_SMUL; MODULE_1_SMUL]) THEN
    SUBGOAL_THEN `~(ring_1 (r:R ring) = ring_0 r)` ASSUME_TAC THENL
     [UNDISCH_TAC `field(k:K ring)` THEN
      UNDISCH_TAC `ring_homomorphism(r:R ring,k:K ring) alg` THEN
      REWRITE_TAC[ring_homomorphism] THEN MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. group_carrier(FST(quotient_module
            (cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar) n)) =
          {group_id(FST(quotient_module
            (cohcarrier_ml_at r L H S k alg thetabar) n))}
          ==> submodule (cohcarrier_ml_at_ring r L S k alg thetabar)
               (cohcarrier_ml_at r L H S k alg thetabar) n
          ==> n = group_carrier(FST(cohcarrier_ml_at r L H S k alg thetabar))`
    ASSUME_TAC THENL [ASM_SMT_TAC[QUOTIENT_MODULE_TRIVIAL]; ALL_TAC] THEN
    REMOVE_THEN "q" (fun qth -> FIRST_ASSUM(fun th0 ->
      MP_TAC(MATCH_MP th0 qth))) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `d1 IN group_carrier(unit_group(integer_mod_ring L)) /\
      b1 IN group_carrier(FST(cohcarrier_ml_at (r:R ring) L H S (k:K ring)
                                alg thetabar))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)
       (cohcarrier_ml_at_frac r L S k alg thetabar (poly_var r (INR d1))) b1
      IN group_carrier(FST(cohcarrier_ml_at r L H S k alg thetabar))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!d. d IN D
          ==> cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar
               (poly_var r (INR d)) IN
              ring_carrier(cohcarrier_ml_at_ring r L S k alg thetabar) /\
              cohcarrier_ml_at_frac r L S k alg thetabar
               (poly_const r (ring_1 r)) IN
              ring_carrier(cohcarrier_ml_at_ring r L S k alg thetabar)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        USE_THEN "one" SUBST1_TAC THEN REWRITE_TAC[RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d x. d IN D /\
            x IN group_carrier(FST(cohcarrier_ml_at (r:R ring) L H S
                                     (k:K ring) alg thetabar))
            ==>
              (fl:((int^2^2->R)#
                  ((num+int->num)->R)->bool)->R)(SND(cohcarrier_ml_at r L H S
                    k alg thetabar)
                    (cohcarrier_ml_at_frac r L S k alg thetabar
                      (poly_var r (INR d))) x) = fl x /\
                SND(cohcarrier_ml_at r L H S k alg thetabar)
                 (cohcarrier_ml_at_frac r L S k alg thetabar
                   (poly_const r (ring_1 r))) x = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        USE_THEN "one" SUBST1_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "one" (K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`cohcarrier_ml_at_ring (r:R ring) L S (k:K ring) alg thetabar`;
      `FST(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)`;
      `SND(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)`;
      `r:R ring`; `fl:((int^2^2->R)#((num+int->num)->R)->bool)->R`;
        `D:int->bool`;
      `\d. cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar
            (poly_var r (INR d))`;
      `\d:int. cohcarrier_ml_at_frac (r:R ring) L S (k:K ring) alg thetabar
                (poly_const r (ring_1 r))`;
      `SND(cohcarrier_ml_at (r:R ring) L H S (k:K ring) alg thetabar)
        (cohcarrier_ml_at_frac r L S k alg thetabar (poly_var r (INR d1)))
        b1`] ML_IAC_RA80_SPAN_AVOID) THEN
    BETA_TAC THEN REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "fb" (STRIP_ASSUME_TAC o CONV_RULE(TOP_DEPTH_CONV let_CONV) o
      REWRITE_RULE[cohcarrier_tw_free_basis; cohcarrier_tw_ml]) THEN
    REWRITE_TAC[cohcarrier_tw_ml] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:((int^2^2->R)#((num+int->num)->R)->bool)` THEN EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:((int^2^2->R)#((num+int->num)->R)->bool)` o
      check (is_uexists o snd o dest_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(D0:int->bool) CROSS
      (b:((int^2^2->R)#((num+int->num)->R)->bool)->bool) = {}` SUBST1_TAC
        THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GEN_ALL(CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS))] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SMT_TAC[]]);;

(* ra81_tw_free_zero: iaavoid.ml, class K. *)

let ML_IAC_RA81_TW_FREE_ZERO = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (thetabar:num+int->K) (V:num->bool).
     ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> thetabar g IN ring_carrier k) /\
     cohcarrier_tw_free r p N Tp Q S k alg thetabar /\
     trivial_group(FST(cohcarrier_tw_char_quotient r p N Tp Q S k alg thetabar
                         (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q)
                           V)
                         (\d. ring_1 r)))
     ==> trivial_group(FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_free; trivial_group] THEN
  STRIP_TAC THEN MATCH_MP_TAC ML_IAC_RA80_FREE_COINV_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`D0:int->bool`; `b:((int^2^2->R)#((num+int->num)->R)->bool)->bool`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) V`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cohcarrier_tw_diamonds_at; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ra81_stepc_f: iaavoid.ml, class K. *)

let ML_IAC_RA81_STEPC_F = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K)
    n (Q:num->bool) (al:num->K).
     ia_tw_free_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar /\
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
     DISJOINT Tp Q /\ ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> ia_tw_theta thetabar Q al g IN ring_carrier k) /\
     trivial_group(FST(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
           (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp) S k alg
           (ia_tw_theta thetabar Q al)))
     ==> trivial_group(FST(cohcarrier_tw_ml r p N Tp Q S k alg
                            (ia_tw_theta thetabar Q al)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ia_tw_free_hyp; ia_tw_coinv_hyp] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`n:num`; `Q:num->bool`; `al:num->K`])
   (CONJUNCTS_THEN2
     (MP_TAC o SPECL [`n:num`; `Q:num->bool`; `al:num->K`; `Q:num->bool`])
     STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN
  SUBGOAL_THEN `(Tp UNION Q) DIFF Q = (Tp:num->bool)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ML_IAC_RA81_TW_FREE_ZERO THEN EXISTS_TAC `Q:num->bool` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  ASM_REWRITE_TAC[]);;

(* ra81_tw_empty: iaavoid.ml, class K. *)

let ML_IAC_RA81_TW_EMPTY = prove
 (`(!p M. cohcarrier_tw_units p M {} =
          group_carrier(unit_group(integer_mod_ring M))) /\
   (!N. cohcarrier_tw_level N {} = N)`,
  REWRITE_TAC[cohcarrier_tw_units; cohcarrier_tw_level; NOT_IN_EMPTY;
              NPRODUCT_CLAUSES; MULT_CLAUSES] THEN
  SET_TAC[]);;

(* ra81_ia_empty: iaavoid.ml, class K. *)

let ML_IAC_RA81_IA_EMPTY = prove
 (`!(k:K ring) (thetabar:num+int->K) (al:num->K).
     ia_tw_theta thetabar {} al = thetabar /\ ia_tw_alpha k thetabar {} al`,
  REWRITE_TAC[ia_tw_theta; ia_tw_alpha; NOT_IN_EMPTY; ETA_AX]);;

(* ra81_tw_set_empty: iaavoid.ml, class K. *)

let ML_IAC_RA81_TW_SET_EMPTY = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n.
     tw_set qb k rb Sg p n {}`,
  REWRITE_TAC[tw_set; FINITE_EMPTY; NOT_IN_EMPTY]);;

(* ra81_stepc_f0: iaavoid.ml, class K. *)

let ML_IAC_RA81_STEPC_F0 = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
     ia_tw_free_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ~ia_modular_level r N S k alg thetabar /\
     ~(N = 0) /\ (!v:num. v IN Tp ==> v divides N) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k)
     ==> trivial_group(FST(cohcarrier_tw_ml r p N Tp {} S k alg thetabar))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ia_tw_free_hyp; ia_tw_coinv_hyp; ia_modular_level] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`1:num`; `{}:num->bool`; `\q:num. ring_0 (k:K ring)`])
   (CONJUNCTS_THEN2
     (MP_TAC o SPECL [`1:num`; `{}:num->bool`; `\q:num. ring_0 (k:K ring)`;
                      `Tp:num->bool`])
     STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ML_IAC_RA81_TW_SET_EMPTY; ML_IAC_RA81_IA_EMPTY;
    ML_IAC_RA81_TW_EMPTY; UNION_EMPTY;
              DIFF_EQ_EMPTY; SUBSET_REFL; LE_REFL] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ML_IAC_RA81_TW_FREE_ZERO THEN EXISTS_TAC `Tp:num->bool` THEN
  ASM_REWRITE_TAC[ML_IAC_RA81_TW_EMPTY; UNION_EMPTY] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  ASM_REWRITE_TAC[trivial_group]);;

(* ra81_stepc_qold: iaavoid.ml, class K. *)

let ML_IAC_RA81_STEPC_QOLD = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K)
    n (Q:num->bool) (al:num->K).
     ia_tw_qold_hyp qb rb Sg r p N Tp S k alg thetabar /\
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
     trivial_group(FST(cohcarrier_tw_ml r p N Tp {} S k alg thetabar))
     ==> trivial_group(FST(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
           (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp) S k alg
           (ia_tw_theta thetabar Q al)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ia_tw_qold_hyp; cohcarrier_tw_ml; ML_IAC_RA81_TW_EMPTY;
    UNION_EMPTY]
    THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`n:num`; `Q:num->bool`; `al:num->K`]) STRIP_ASSUME_TAC)
     THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
      num)->R)->bool)` (fun th ->
    MP_TAC(MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY
     (REWRITE_RULE[GSYM ISOMORPHIC_MODULE_GEN]
       (EXISTS (mk_exists(`f:((int^2^2->R)#((num+int->num)->R)->bool)->
         ((int^2^2->R)#((num+int->num)->R)->bool)`,concl(CONJUNCT1
           th)),`f:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#
             ((num+int->num)->R)->bool)`)
               (CONJUNCT1 th)))))) THEN
  ASM_REWRITE_TAC[FST]);;

(* ra81_quotient_trivial: iaavoid.ml, class K. *)

let ML_IAC_RA81_QUOTIENT_TRIVIAL = prove
 (`!(A:S ring) (M:B group#(S->B->B)) n.
     module A M /\ submodule A M n /\ trivial_group(FST M)
     ==> trivial_group(FST(quotient_module M n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN
  MP_TAC(ISPECL [`A:S ring`; `M:B group#(S->B->B)`; `n:B->bool`]
    QUOTIENT_MODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `trivial_group(FST(M:B group#(S->B->B)))` THEN
  UNDISCH_TAC `submodule (A:S ring) (M:B group#(S->B->B)) n` THEN
  SPEC_TAC(`M:B group#(S->B->B)`,`M:B group#(S->B->B)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; submodule; subgroup_of; trivial_group] THEN
  REPEAT STRIP_TAC THEN ASM SET_TAC[]);;

(* ra81_char_quotient_trivial: iaavoid.ml, class K. *)

let ML_IAC_RA81_CHAR_QUOTIENT_TRIVIAL = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (thetabar:num+int->K) (D:int->bool) (psi:int->R).
     ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> thetabar g IN ring_carrier k) /\
     trivial_group(FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar))
     ==> trivial_group(FST(cohcarrier_tw_char_quotient r p N Tp Q S k alg
                            thetabar D psi))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_char_span] THEN
  MATCH_MP_TAC ML_IAC_RA81_QUOTIENT_TRIVIAL THEN
  EXISTS_TAC `cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) S
                (k:K ring) alg thetabar` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_ml; cohcarrier_ml_at_ring] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_ML_AT_GENS THEN
    ASM_SIMP_TAC[COHCARRIER_TW_UNITS_SUBGROUP];
    DISCH_TAC THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[]]);;

(* ra82_stepc_m1: iaavoid.ml, class K. *)

let ML_IAC_RA82_STEPC_M1 = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K)
    n (Q:num->bool) (al:num->K).
     ia_tw_free_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ia_tw_qold_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ~ia_modular_level r N S k alg thetabar /\
     ~(N = 0) /\ (!v:num. v IN Tp ==> v divides N) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k) /\
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
     DISJOINT Tp Q /\ ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> ia_tw_theta thetabar Q al g IN ring_carrier k)
     ==> trivial_group(FST(cohcarrier_tw_char_quotient r p N Tp Q S k alg
            (ia_tw_theta thetabar Q al)
            (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
            (\d. ring_1 r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`] ML_IAC_RA81_STEPC_F0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`;
    `Q:num->bool`; `al:num->K`] ML_IAC_RA81_STEPC_QOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`;
    `Q:num->bool`; `al:num->K`] ML_IAC_RA81_STEPC_F) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ML_IAC_RA81_CHAR_QUOTIENT_TRIVIAL THEN ASM_REWRITE_TAC[]);;

(* ra82_stepc_lowered: iaavoid.ml, class K. *)

let ML_IAC_RA82_STEPC_LOWERED = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) v0 (S:num->bool) (k:K ring) (alg:R->K)
    (thetabar:num+int->K) n (Q:num->bool) (al:num->K).
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. thetabar g IN ring_carrier k) /\
     ~(N = 0) /\
     (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
     v0 IN Tp /\
     (!l. prime l /\ l divides N * p
          ==> ideal_generated
                (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg) /\
     ia_tw_free_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) S k alg thetabar /\
     ia_tw_coinv_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) S k alg thetabar
       /\
     ia_tw_qold_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) S k alg thetabar /\
     ~ia_modular_level r (N DIV v0) S k alg thetabar /\
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al
     ==> trivial_group(FST(cohcarrier_tw_char_quotient r p (N DIV v0)
            (Tp DELETE v0) Q S k alg (ia_tw_theta thetabar Q al)
            (cohcarrier_tw_diamonds_at (cohcarrier_tw_level (N DIV v0) Q)
               (Tp DELETE v0))
            (\d. ring_1 r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`; `v0:num`] ML_IAC_RA82_DIV_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
    `Sg:(A->bool)->bool`; `p:num`; `n:num`; `Q:num->bool`; `N:num`;
    `(N:num) DIV (v0:num)`; `(Tp:num->bool) DELETE (v0:num)`]
      ML_IAC_RA82_TW_SIDE)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `r:R ring`; `p:num`; `(N:num) DIV (v0:num)`; `(Tp:num->bool) DELETE
      (v0:num)`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`;
    `Q:num->bool`; `al:num->K`] ML_IAC_RA82_STEPC_M1) THEN
  ASM_SIMP_TAC[ML_IAC_RA82_THETA_CARRIER]);;

(* ra82_stepd: iaavoid.ml, class K.                                          *)
(* NOT the statement of iaavoid.ml: ml_ia_steinberg_hyp                      *)
(* (FLT/ml_q_defs.ml) stands for ia_tw_steinberg_hyp, and the diamond        *)
(* of the determinant clause is hop (INR (&l rem &L)) where iaavoid.ml has   *)
(* hop (INR (&l)). The proof unfolds the new constant.                       *)

let ML_IAC_RA82_STEPD = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K)
    (v0:num) (lam:R) n (Q:num->bool) (al:num->K) j
      (rho:(A->A)->(((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#
        ((num+int->num)->R)->bool))^2^2)
    (v:A->bool) (m:A->bool) (f:A->A)
      (dd:((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
        num)->R)->bool)).
     ml_ia_steinberg_hyp qb rb Sg r p N Tp S k alg thetabar v0 lam /\
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
     (let L = cohcarrier_tw_level N Q
      and th = ia_tw_theta thetabar Q al in
      let TT = cohcarrier_tw_hecke_ring r p N Tp Q S k alg th
      and ML = cohcarrier_tw_ml r p N Tp Q S k alg th
      and M1 = cohcarrier_tw_char_quotient r p (N DIV v0) (Tp DELETE v0) Q S k
                 alg th
                 (cohcarrier_tw_diamonds_at (cohcarrier_tw_level (N DIV v0) Q)
                    (Tp DELETE v0)) (\d. ring_1 r) in
      let hop = \g. RESTRICTION (group_carrier(FST ML))
                    (SND ML (cohcarrier_ml_at_frac r L S k alg th
                              (poly_var r g))) in
      maximal_ideal TT j /\
      galois_rep_adic (subfield_generated qb {},qb) I TT j rho /\
      (!l (v:A->bool) (m:A->bool) (f:A->A).
          prime l /\ ~(l IN S) /\ ~(l divides L * p) /\
          valuation_lies_over qb (v,m) l /\
          is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
          ==> ring_matrix_trace TT (rho f) = hop (INL l) /\
              ring_matrix_det TT (rho f) =
              ring_mul TT (ring_of_num TT l)
                (hop (INR ((&l:int) rem &L)))) /\
      trivial_group(FST M1) /\
      valuation_lies_over qb (v,m) v0 /\
      is_frobenius_at (subfield_generated qb {},qb) I (v,m) v0 f /\
      dd = ring_sub TT (ring_pow TT (ring_matrix_trace TT (rho f)) 2)
             (ring_mul TT (ring_of_num TT 4) (ring_matrix_det TT (rho f))))
     ==> let L = cohcarrier_tw_level N Q
         and th = ia_tw_theta thetabar Q al in
         let ML = cohcarrier_tw_ml r p N Tp Q S k alg th
         and M0 = cohcarrier_tw_char_quotient r p N Tp Q S k alg th
                    (cohcarrier_tw_diamonds_at L Tp) (\d. ring_1 r) in
         !P x. P IN ring_carrier(cohcarrier_ml_at_ring r L S k alg th) /\
               RESTRICTION (group_carrier(FST ML)) (SND ML P) = dd /\
               x IN group_carrier(FST M0)
               ==> ?y. y IN group_carrier(FST M0) /\
                       SND M0 P x =
                       SND M0 (cohcarrier_ml_at_frac r L S k alg th
                                (poly_const r lam)) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_ia_steinberg_hyp; trivial_group] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`n:num`; `Q:num->bool`; `al:num->K`;
     `j:(((int^2^2->R)#((num+int->num)->R)->bool)->((int^2^2->R)#((num+int->
       num)->R)->bool))->bool`;
                    `rho:(A->A)->(((int^2^2->R)#((num+int->num)->R)->bool)->
                      ((int^2^2->R)#((num+int->num)->R)->bool))^2^2`])
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[]);;

(* ra107_cs: iaavoid.ml, class K. *)

let ML_IAC_RA107_CS = prove
 (`!(r:R ring) (s:V->bool) (ks:X->bool) (xi:X->R) (y:X->num->V).
     ring_homomorphism(powser_ring r s,scalar_slices_ring r s ks xi y)
       (ring_coset (powser_ring r s)
          (ideal_generated (powser_ring r s)
             (UNIONS {slice_relations r (xi a) (y a) | a IN ks}))) /\
     IMAGE (ring_coset (powser_ring r s)
              (ideal_generated (powser_ring r s)
                 (UNIONS {slice_relations r (xi a) (y a) | a IN ks})))
           (ring_carrier(powser_ring r s)) =
     ring_carrier(scalar_slices_ring r s ks xi y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scalar_slices_ring; GSYM ring_epimorphism]
    THEN
  MATCH_MP_TAC RING_EPIMORPHISM_RING_COSET THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]);;

(* ra107_din: iaavoid.ml, class K. *)

let ML_IAC_RA107_DIN = prove
 (`!(r:R ring) (s:V->bool) (ks:X->bool) (xi:X->R) (y:X->num->V) (a0:X).
     (!a i. a IN ks /\ i IN 1..6 ==> y a i IN s) /\ a0 IN ks
     ==> ring_coset (powser_ring r s)
           (ideal_generated (powser_ring r s)
              (UNIONS {slice_relations r (xi a) (y a) | a IN ks}))
           (poly_mul r (poly_const r (ring_of_num r 4))
              (poly_add r
                 (poly_mul r (poly_var r (y a0 4)) (poly_var r (y a0 4)))
                 (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6)))))
         IN ring_carrier(scalar_slices_ring r s ks xi y) /\
         (!c. c IN ring_carrier r
              ==> ring_coset (powser_ring r s)
                    (ideal_generated (powser_ring r s)
                       (UNIONS {slice_relations r (xi a) (y a) | a IN ks}))
                    (poly_const r c)
                  IN ring_carrier(scalar_slices_ring r s ks xi y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `s:V->bool`; `ks:X->bool`; `xi:X->R`;
    `y:X->num->V`] ML_IAC_RA107_CS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN `(y:X->num->V) a0 4 IN s /\ y a0 5 IN s /\ y a0 6 IN s`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. a IN ring_carrier(powser_ring (r:R ring) (s:V->bool)) /\
                      b IN ring_carrier(powser_ring r s)
                      ==> poly_mul r a b IN ring_carrier(powser_ring r s) /\
                          poly_add r a b IN ring_carrier(powser_ring r s)`
                            ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_MUL th) THEN MP_TAC(MATCH_MP
      RING_ADD th)) THEN
    REWRITE_TAC[POWSER_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC] THEN MATCH_MP_TAC FUN_IN_IMAGE
    THEN
  ASM_SIMP_TAC[POWSER_VAR; POWSER_CONST; RING_OF_NUM]);;

(* ========================================================================= *)
(* PART 2: the rank at the trivial character and the local values (6         *)
(* theorems, 25 values).                                                     *)
(* ========================================================================= *)

(* ra105_frac (a function): iaavoid.ml, class K. *)

let ml_iac_ra105_frac M thb (a,b,c,d) =
  MP_TAC(ISPECL [`r:R ring`; M; `S:num->bool`; `k:K ring`; `alg:R->K`; thb]
    ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC a)
    (CONJUNCTS_THEN2 (LABEL_TAC b) (CONJUNCTS_THEN2 (LABEL_TAC c) (LABEL_TAC
      d))))];;

(* ra105_sA .. ra105_sfrN (strings): iaavoid.ml, class K. *)

let ml_iac_ra105_sA =
  "cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) S (k:K ring) \
    alg (th:num+int->K)"
and ml_iac_ra105_sAN =
  "cohcarrier_ml_at_ring (r:R ring) N S (k:K ring) alg (thetabar:num+int->K)"
and ml_iac_ra105_sML =
  "cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q) \
    (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
      ring) alg (th:num+int->K)"
and ml_iac_ra105_sM1 =
  "cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q) \
    (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp) S (k:K ring) alg
      (th:num+int->K)"
and ml_iac_ra105_sMN =
  "cohcarrier_ml_at (r:R ring) N (cohcarrier_tw_units p N Tp) S (k:K ring) \
    alg (thetabar:num+int->K)"
and ml_iac_ra105_sfr =
  "cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) S (k:K ring) \
    alg (th:num+int->K)"
and ml_iac_ra105_sfrN =
  "cohcarrier_ml_at_frac (r:R ring) N S (k:K ring) alg (thetabar:num+int->K)";;

(* ra105_t (a function): iaavoid.ml, class K. *)

let ml_iac_ra105_t s = parse_term s;;

(* ra105_X (a value): iaavoid.ml, class K. *)

let ml_iac_ra105_X = "((int^2^2->R)#((num+int->num)->R)->bool)";;

(* ra105_adin (a function): iaavoid.ml, class K. *)

let ml_iac_ra105_adin V lab =
  SUBGOAL_THEN (ml_iac_ra105_t
    ("!d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) " ^ V ^
     " ==> (" ^ ml_iac_ra105_sfr ^ ") (poly_var r (INR d)) IN ring_carrier(" ^
       ml_iac_ra105_sA ^ ")"))
    (LABEL_TAC lab) THENL
   [X_GEN_TAC `d:int` THEN REWRITE_TAC[cohcarrier_tw_diamonds_at;
     IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "fvL" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC];;

(* ra104_diff_span: iaavoid.ml, class A. *)
(* The form for the trivial character; the head adapts it. *)

let ML_IAC_RA104_DIFF_SPAN = prove
 (`!(s:S ring) (G:X group) (e:S->X->X) (ad:I->S) (D:I->bool) (u:S).
     module s (G,e) /\ (!d. d IN D ==> ad d IN ring_carrier s) /\ u = ring_1 s
     ==> module_span s (G,e)
          {group_mul G (e (ad d) x) (group_inv G (e u x)) | d,x |
           d IN D /\ x IN group_carrier G} =
         group_carrier(subgroup_generated G
          {y | ?d x. d IN D /\ x IN group_carrier G /\
                     y = group_mul G (e (ad d) x) (group_inv G x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhand(concl th)))) THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
   [MODULE_SMUL; MODULE_1_SMUL; MODULE_SMUL_MUL; MODULE_MUL_SMUL;
     MODULE_SMUL_INV]) THEN
  SUBGOAL_THEN
   `{group_mul G ((e:S->X->X) (ad d) x) (group_inv G (e (ring_1 s) x)) | d,x |
     (d:I) IN D /\ x IN group_carrier G} =
    {y | ?d x. d IN D /\ x IN group_carrier G /\
               y = group_mul G (e (ad d) x) (group_inv G x)}` SUBST1_TAC
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:X` THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `d:I` (X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC))
      THEN
    MAP_EVERY EXISTS_TAC [`d:I`; `x:X`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ML_IAC_RA102_SPAN_STABLE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
    THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:X` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:I` (X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC))
      THEN
    SUBGOAL_THEN `(ad:I->S) d IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    MAP_EVERY X_GEN_TAC [`c:S`; `y:X`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `d:I` (X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(ad:I->S) d IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:S->X->X) ((ad:I->S) d) x IN group_carrier G /\
                  e c x IN group_carrier G /\
                  e c (e (ad d) x) = e (ad d) (e c x)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (s:S ring) (G:X group,e:S->X->X)`));
        ASSUME `(c:S) IN ring_carrier s`; ASSUME `(ad:I->S) d IN ring_carrier
          s`;
        ASSUME `(x:X) IN group_carrier G`] THEN
      MP_TAC(ISPECL [`s:S ring`; `c:S`; `(ad:I->S) d`] RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`d:I`; `(e:S->X->X) c x`] THEN
    ASM_SIMP_TAC[GROUP_INV]]);;

(* ra105_cspan (a function): iaavoid.ml, class A. *)
(* The form for the trivial character; the head adapts it. *)

let ml_iac_ra105_cspan V lab =
  let ML = `cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
     (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
       ring) alg (th:num+int->K)`
  and fr = `cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) S (k:K
    ring) alg (th:num+int->K)`
  and A = `cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) S (k:K
    ring) alg (th:num+int->K)` in
  let D = mk_comb(mk_comb(`cohcarrier_tw_diamonds_at`,`cohcarrier_tw_level N
    Q`),V) in
  let lhs0 = list_mk_comb(`cohcarrier_tw_char_span (r:R ring) p N Tp Q S (k:K
    ring) alg (th:num+int->K)`,
     [D; `\d:int. ring_1 (r:R ring)`]) in
  let th0 = BETA_RULE(ISPECL [A; mk_icomb(`FST:A#B->A`, ML);
    mk_icomb(`SND:A#B->B`, ML);
      mk_abs(`d:int`, mk_comb(fr, `poly_var (r:R ring) (INR
        (d:int):num+int):(num+int->num)->R`)); D;
      mk_comb(fr, `poly_const (r:R ring) (ring_1 r):(num+int->num)->R`)]
        ML_IAC_RA104_DIFF_SPAN) in
  SUBGOAL_THEN (mk_eq(lhs0, rand(rand(concl th0)))) (LABEL_TAC lab) THENL
   [REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN BETA_TAC THEN
    MP_TAC th0 THEN REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `d:int` THEN REWRITE_TAC[cohcarrier_tw_diamonds_at;
          IN_ELIM_THM] THEN
        STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ra105_eN (a function): iaavoid.ml, class V. *)

let ml_iac_ra105_eN () = ml_iac_ra105_t ("\\c. SND(" ^ ml_iac_ra105_sMN ^
  ") ((" ^ ml_iac_ra105_sfrN ^
  ") (poly_const r c))");;

(* ra105_fqinst (a value): iaavoid.ml, class V. *)

let ml_iac_ra105_fqinst = USE_THEN "csQ" (fun csq -> USE_THEN "csT" (fun cst ->
  USE_THEN "himg" (fun himg ->
  MP_TAC(BETA_RULE(ISPECL [`r:R ring`; ml_iac_ra105_t ml_iac_ra105_sA;
    ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfr ^
      ") o (poly_const (r:R ring):R->(num+int->num)->R)");
    ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sML ^ ")"); ml_iac_ra105_t ("SND(" ^
      ml_iac_ra105_sML ^ ")");
    ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sMN ^ ")"); ml_iac_ra105_eN ();
    ml_iac_ra105_t ("\\d:int. (" ^ ml_iac_ra105_sfr ^
      ") (poly_var r (INR d))");
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q`;
    lhs(concl cst); rand(concl csq); rand(concl himg);
    ml_iac_ra105_t ("h:" ^ ml_iac_ra105_X ^ "->" ^ ml_iac_ra105_X)]
    ML_IAC_RA104_PSIQ_FQ)))));;

(* ra105_hinst (a value): iaavoid.ml, class V. *)

let ml_iac_ra105_hinst = USE_THEN "csQ" (fun csq ->
  MP_TAC(BETA_RULE(ISPECL [`r:R ring`; ml_iac_ra105_t ml_iac_ra105_sA;
    ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfr ^
      ") o (poly_const (r:R ring):R->(num+int->num)->R)");
    ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sML ^ ")"); ml_iac_ra105_t ("SND(" ^
      ml_iac_ra105_sML ^ ")");
    ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sM1 ^ ")"); ml_iac_ra105_t ("SND(" ^
      ml_iac_ra105_sM1 ^ ")");
    ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sMN ^ ")"); ml_iac_ra105_eN ();
    ml_iac_ra105_t ("\\d:int. (" ^ ml_iac_ra105_sfr ^
      ") (poly_var r (INR d))");
    ml_iac_ra105_t ("\\(d:int) x. SND(" ^ ml_iac_ra105_sMN ^ ") ((" ^
      ml_iac_ra105_sfrN ^
      ") (poly_var r (INR d))) x");
    `\d:int. d rem &N`; `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q)
      Tp`;
    `cohcarrier_tw_diamonds_at N Tp`; rand(concl csq);
    ml_iac_ra105_t ("zphi:(" ^ ml_iac_ra105_X ^ "->bool)->" ^ ml_iac_ra105_X);
      ml_iac_ra105_t ("f:" ^
      ml_iac_ra105_X ^ "->" ^ ml_iac_ra105_X)]
    ML_IAC_RA104_PSIQ_H)));;

(* ra105_mlfact (a function): iaavoid.ml, class V. *)

let ml_iac_ra105_mlfact M H thb lab =
  MP_TAC(ISPECL [`r:R ring`; M; H; `S:num->bool`; `k:K ring`; `alg:R->K`; thb]
    MODULE_COHCARRIER_ML_AT_GENS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN DISCH_THEN(LABEL_TAC lab)];;

(* ra105_psiq_inst: iaavoid.ml, class K. *)

let ML_IAC_RA105_PSIQ_INST = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (thetabar:num+int->K).
     ~(N = 0) /\ ~(nproduct Q I = 0) /\ coprime(N,nproduct Q I) /\
     nproduct Tp I divides N /\ DISJOINT Tp Q /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     (!v:num. v IN Tp ==> v divides N) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> th g IN ring_carrier k) /\
     (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k) /\
     isomorphic_module
      (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) S k alg th)
      (cohcarrier_tw_char_quotient r p N Tp Q S k alg th
         (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q) (\d. ring_1
           r),
       cohcarrier_ml_at r (cohcarrier_tw_level N Q)
         (cohcarrier_tw_units p (cohcarrier_tw_level N Q) ((Tp UNION Q) DIFF
           Q))
         S k alg th) /\
     (?f. module_isomorphism r
           ((FST(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg
                   thetabar),
             (\a. SND(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k
               alg
                        thetabar)
                    (cohcarrier_ml_at_frac r N S k alg thetabar
                       (poly_const r a)))),
            (FST(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp) S k
                     alg th),
             (\a. SND(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                        (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp)
                        S k alg th)
                    (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k
                      alg th
                       (poly_const r a))))) f /\
          (!d x. d IN group_carrier(unit_group(integer_mod_ring
                        (cohcarrier_tw_level N Q))) /\
                 x IN group_carrier(FST(cohcarrier_ml_at r N
                        (cohcarrier_tw_units p N Tp) S k alg thetabar))
                 ==> f (SND(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp)
                              S k alg thetabar)
                         (cohcarrier_ml_at_frac r N S k alg thetabar
                            (poly_var r (INR (d rem &N)))) x) =
                     SND(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                           (cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                             Tp)
                           S k alg th)
                       (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k
                          alg th (poly_var r (INR d))) (f x)))
     ==> let M0 = cohcarrier_tw_char_quotient r p N Tp Q S k alg th
                   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                   (\d. ring_1 r)
         and MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg
                     thetabar
         and fr = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg th
         and frN = cohcarrier_ml_at_frac r N S k alg thetabar in
         let nN = group_carrier(subgroup_generated (FST MLN)
                    {y | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                               x IN group_carrier(FST MLN) /\
                               y = group_mul (FST MLN)
                                    (SND MLN (frN (poly_var r (INR d))) x)
                                    (group_inv (FST MLN) x)}) in
         ?fq. group_homomorphism (FST M0,quotient_group (FST MLN) nN) fq /\
              (!c y. c IN ring_carrier r /\ y IN group_carrier(FST M0)
                     ==> fq (SND M0 (fr (poly_const r c)) y) =
                         SND(quotient_module
                               (FST MLN,\c. SND MLN (frN (poly_const r c)))
                                 nN)
                           c (fq y)) /\
              (!z. z IN group_carrier(quotient_group (FST MLN) nN)
                   ==> ?y. y IN group_carrier(FST M0) /\ fq y = z) /\
              (!d y. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q)
                Q /\
                     y IN group_carrier(FST M0)
                     ==> fq (SND M0 (fr (poly_var r (INR d))) y) = fq y) /\
              (!y. y IN group_carrier(FST M0) /\
                   fq y = group_id(quotient_group (FST MLN) nN)
                   ==> y IN group_carrier(subgroup_generated (FST M0)
                         {z | ?d y. d IN cohcarrier_tw_diamonds_at
                                          (cohcarrier_tw_level N Q) Q /\
                                    y IN group_carrier(FST M0) /\
                                    z = group_mul (FST M0)
                                         (SND M0 (fr (poly_var r (INR d))) y)
                                         (group_inv (FST M0) y)}))`,
  (INTRO_TAC
    "!r p N Tp Q S k alg th thetabar; n0 q0 cop tpd disj dvl dvn fk ra thg \
      thbg coinv (@f. qiso qd)" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV))
  THEN
  (SUBGOAL_THEN `(Tp UNION Q) DIFF Q = Tp:num->bool`
    (fun th -> REMOVE_THEN "coinv" (MP_TAC o REWRITE_RULE[th;
      ISOMORPHIC_MODULE_GEN])) THENL
   [UNDISCH_TAC `DISJOINT (Tp:num->bool) Q` THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
      `zphi:(((int^2^2->R)#((num+int->num)->R)->bool)->bool)->((int^2^2->R)#
        ((num+int->num)->R)->bool)` (LABEL_TAC "zphi"))] THEN
  SUBGOAL_THEN `~(cohcarrier_tw_level N Q = 0)` (LABEL_TAC "l0") THENL
   [REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0] THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
    subgroup_of
     unit_group(integer_mod_ring(cohcarrier_tw_level N Q))` (LABEL_TAC "uL")
       THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp subgroup_of
     unit_group(integer_mod_ring(cohcarrier_tw_level N Q))` (LABEL_TAC "uT")
       THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN REPEAT STRIP_TAC THEN
    USE_THEN "dvl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_tw_units p N Tp subgroup_of
    unit_group(integer_mod_ring N)`
    (LABEL_TAC "uN") THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
  ml_iac_ra105_mlfact `cohcarrier_tw_level N Q`
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`
      `th:num+int->K` "mML" THEN
  ml_iac_ra105_mlfact `cohcarrier_tw_level N Q`
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp` `th:num+int->K`
      "mM1" THEN
  ml_iac_ra105_mlfact `N:num` `cohcarrier_tw_units p N Tp`
    `thetabar:num+int->K`
    "mMN" THEN
  ml_iac_ra105_frac `cohcarrier_tw_level N Q` `th:num+int->K`
    ("fhL","fvL","fmL","f1L") THEN
  ml_iac_ra105_frac `N:num` `thetabar:num+int->K` ("fhN","fvN","fmN","f1N")
    THEN
  ml_iac_ra105_cspan `Tp:num->bool` "csT" THEN ml_iac_ra105_cspan `Q:num->bool`
    "csQ")
  THEN
  (MP_TAC(SPECL [`N:num`; `Q:num->bool`; `Tp:num->bool`] ML_IAC_RA102_DIAM_CRT)
    THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "crt1") (LABEL_TAC "crt2"))] THEN
  SUBGOAL_THEN (ml_iac_ra105_t ("module r (FST(" ^ ml_iac_ra105_sMN ^ ")," ^
     "\\c. SND(" ^ ml_iac_ra105_sMN ^ ") ((" ^ ml_iac_ra105_sfrN ^
       ") (poly_const r c)))"))
       (LABEL_TAC "mrN")
  THENL
   [MP_TAC(ISPECL [`r:R ring`; ml_iac_ra105_t ml_iac_ra105_sAN;
      ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfrN ^
        ") o (poly_const (r:R ring):R->(num+int->num)->R)");
      ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sMN ^ ")"); ml_iac_ra105_t ("SND("
        ^ ml_iac_ra105_sMN ^ ")")]
      MODULE_RESTRICT_SCALARS) THEN
    REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "fhN" ACCEPT_TAC; USE_THEN "mMN" ACCEPT_TAC];
    ALL_TAC] THEN
  ml_iac_ra105_adin "Tp" "adT" THEN ml_iac_ra105_adin "Q" "adQ")
  THEN
  (ml_iac_ra105_hinst THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fhL" ACCEPT_TAC;
      REWRITE_TAC[PAIR] THEN USE_THEN "mML" ACCEPT_TAC;
      REWRITE_TAC[PAIR] THEN USE_THEN "mM1" ACCEPT_TAC;
      USE_THEN "mrN" ACCEPT_TAC;
      REWRITE_TAC[PAIR] THEN USE_THEN "csQ" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mML" ACCEPT_TAC;
      REWRITE_TAC[PAIR] THEN USE_THEN "csQ" (SUBST1_TAC o SYM) THEN
      USE_THEN "zphi" MP_TAC THEN
      REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_ml] THEN
      DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[o_THM] THEN USE_THEN "qiso" ACCEPT_TAC;
      USE_THEN "adT" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`d:int`; ml_iac_ra105_t ("x:" ^ ml_iac_ra105_X)]
        THEN
      REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "qd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`d:int`; ml_iac_ra105_t ("x:" ^ ml_iac_ra105_X)]
        THEN
      REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [ml_iac_ra105_t ml_iac_ra105_sAN; ml_iac_ra105_t ("FST(" ^
        ml_iac_ra105_sMN ^ ")");
        ml_iac_ra105_t ("SND(" ^ ml_iac_ra105_sMN ^ ")")] MODULE_SMUL) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [USE_THEN "mMN" ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      CONJ_TAC THENL [USE_THEN "fvN" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "crt1" ACCEPT_TAC;
      USE_THEN "crt2" ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN (ml_iac_ra105_t ("h:" ^ ml_iac_ra105_X ^ "->" ^
      ml_iac_ra105_X))
      (CONJUNCTS_THEN2 (LABEL_TAC "hmh") (CONJUNCTS_THEN2 (LABEL_TAC "hon")
        (CONJUNCTS_THEN2 (LABEL_TAC "hker") (LABEL_TAC "himg")))))])
  THEN
  (ml_iac_ra105_fqinst THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fhL" ACCEPT_TAC;
      REWRITE_TAC[PAIR] THEN USE_THEN "mML" ACCEPT_TAC;
      USE_THEN "mrN" ACCEPT_TAC;
      REWRITE_TAC[PAIR; cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mML" ACCEPT_TAC;
      USE_THEN "adQ" ACCEPT_TAC;
      REWRITE_TAC[];
      USE_THEN "hmh" ACCEPT_TAC;
      USE_THEN "hon" ACCEPT_TAC;
      USE_THEN "hker" ACCEPT_TAC;
      USE_THEN "csT" SUBST1_TAC THEN USE_THEN "himg" ACCEPT_TAC];
    REWRITE_TAC[quotient_module; ML_IAC_RA105_QM; o_THM;
      cohcarrier_tw_char_quotient;
      cohcarrier_tw_ml] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC]));;

(* ra99_m0_dm: iaavoid.ml, class A. *)
(* The form for the trivial character; the head adapts it. *)

let ML_IAC_RA99_M0_DM = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K).
     ~(cohcarrier_tw_level N Q = 0) /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> th g IN ring_carrier k)
     ==> let M0 = cohcarrier_tw_char_quotient r p N Tp Q S k alg th
                   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                   (\d. ring_1 r)
         and fr = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg th
         and R = integer_mod_ring(cohcarrier_tw_level N Q) in
         (!h d y. h IN group_carrier(unit_group R) /\
                  d IN group_carrier(unit_group R) /\
                  y IN group_carrier(FST M0)
                  ==> SND M0 (fr (poly_var r (INR (ring_mul R h d)))) y =
                      SND M0 (fr (poly_var r (INR h)))
                       (SND M0 (fr (poly_var r (INR d))) y)) /\
         (!d y. d IN group_carrier(unit_group R) /\
                y IN group_carrier(FST M0)
                ==> SND M0 (fr (poly_var r (INR d))) y IN
                    group_carrier(FST M0)) /\
         (!h y. h IN cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                       (Tp UNION Q) /\
                y IN group_carrier(FST M0)
                ==> SND M0 (fr (poly_var r (INR h))) y = y) /\
         (!d y. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp /\
                y IN group_carrier(FST M0)
                ==> SND M0 (fr (poly_var r (INR d))) y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_ml] THEN
  SUBGOAL_THEN `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
    subgroup_of unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_TW_UNITS_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `S:num->bool`; `k:K
    ring`; `alg:R->K`;
                 `th:num+int->K`] ML_IAC_RA81_FRAC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN `module (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level
    N Q) S (k:K ring) alg (th:num+int->K)) (cohcarrier_ml_at (r:R ring)
      (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_ml_at_ring] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_ML_AT_GENS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level
    N Q) S (k:K ring) alg (th:num+int->K)) (FST(cohcarrier_ml_at (r:R ring)
      (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)),SND(cohcarrier_ml_at (r:R ring)
       (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
   [MODULE_SMUL; MODULE_1_SMUL]) THEN
  SUBGOAL_THEN `submodule (cohcarrier_ml_at_ring (r:R ring)
    (cohcarrier_tw_level N Q) S (k:K ring) alg (th:num+int->K))
      (cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)) (cohcarrier_tw_char_span (r:R ring) p N Tp Q
       S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r))`
     ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (cohcarrier_ml_at_ring (r:R ring)
    (cohcarrier_tw_level N Q) S (k:K ring) alg (th:num+int->K))
      (FST(cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)),SND(cohcarrier_ml_at (r:R ring)
       (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))) (cohcarrier_tw_char_span (r:R ring) p N Tp Q
       S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r))`
     ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  MP_TAC(ISPECL [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q)
    S (k:K ring) alg (th:num+int->K)`; `FST(cohcarrier_ml_at (r:R ring)
      (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))`; `SND(cohcarrier_ml_at (r:R ring)
       (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))`; `cohcarrier_tw_char_span (r:R ring) p N Tp
       Q S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r)`]
         MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (prove
   (`!(r:A ring) (M:B group#(A->B->B)) (M':C group#(A->C->C)) (f:B->C).
       module_epimorphism r (M,M') f
       ==> (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> f (SND M a x) = SND M' a (f x)) /\
           IMAGE f (group_carrier(FST M)) = group_carrier(FST M')`,
    REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism; module_homomorphism;
                group_epimorphism; FST; SND] THEN MESON_TAC[]))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) (LABEL_TAC "img")) THEN
  SUBGOAL_THEN `!y. y IN group_carrier(FST(quotient_module (cohcarrier_ml_at
    (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)) (cohcarrier_tw_char_span (r:R ring) p N Tp Q
       S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r))))
                    ==> ?x. x IN group_carrier(FST(cohcarrier_ml_at (r:R
                      ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))) /\
                            y = right_coset (FST(cohcarrier_ml_at (r:R ring)
                              (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))) (cohcarrier_tw_char_span (r:R ring) p N Tp Q
       S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r)) x`
    (LABEL_TAC "rep") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN
    group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) ==>
      d IN ring_carrier(integer_mod_ring(cohcarrier_tw_level N Q))`
    ASSUME_TAC THENL [SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit]; ALL_TAC]
      THEN
  SUBGOAL_THEN `!d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q)
    Tp ==> d IN group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level
      N Q)))`
    ASSUME_TAC THENL
   [SIMP_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!h. h IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp
    UNION Q) ==> h IN
      group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`
        ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "rep" (fun th -> FIRST_X_ASSUM(X_CHOOSE_THEN
    `x:(int^2^2->R)#((num+int->num)->R)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o MATCH_MP th)) THENL
   [SUBGOAL_THEN `ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) h d IN
     group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`
       ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`;
       `h:int`; `d:int`]
        GROUP_MUL) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) h d =
                  ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) d h`
                    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ML_IAC_RA79_ML_DIAM_MUL];
    ASM_SIMP_TAC[] THEN USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `SND(cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)) (cohcarrier_ml_at_frac (r:R ring)
       (cohcarrier_tw_level N Q) S (k:K ring) alg (th:num+int->K) (poly_var r
         (INR d))) x` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[ML_IAC_RA79_ML_DIAM_TRIV];
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`FST(cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K))`; `cohcarrier_tw_char_span (r:R ring) p N Tp
       Q S (k:K ring) alg (th:num+int->K)
   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d. ring_1 r)`;
                   `SND(cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)) (cohcarrier_ml_at_frac (r:R ring)
       (cohcarrier_tw_level N Q) S (k:K ring) alg (th:num+int->K) (poly_var r
         (INR d))) x`; `x:(int^2^2->R)#((num+int->num)->R)->bool`]
           RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_div] THEN
    SUBGOAL_THEN `x = SND(cohcarrier_ml_at (r:R ring) (cohcarrier_tw_level N
      Q)
   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)) S (k:K
     ring) alg (th:num+int->K)) (cohcarrier_ml_at_frac (r:R ring)
       (cohcarrier_tw_level N Q) S (k:K ring) alg (th:num+int->K) (poly_const
         r (ring_1 r))) x`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
        THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[cohcarrier_tw_char_span; cohcarrier_tw_ml] THEN
    MATCH_MP_TAC(prove
     (`!(r:A ring) (M:B group#(A->B->B)) s x.
         s SUBSET group_carrier(FST M) /\ x IN s ==> x IN module_span r M s`,
      REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
      MESON_TAC[MODULE_SPAN_SUPERSET; SUBSET])) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN BETA_TAC THEN
      MAP_EVERY X_GEN_TAC [`d1:int`;
        `x1:(int^2^2->R)#((num+int->num)->R)->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `d1 IN
        group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`
          ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N
        Q) S (k:K ring) alg (th:num+int->K) (poly_var r (INR d1)) IN
          ring_carrier(cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level
            N Q) S (k:K ring) alg (th:num+int->K))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RING_1];
      REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      MAP_EVERY EXISTS_TAC [`d:int`;
        `x:(int^2^2->R)#((num+int->num)->R)->bool`] THEN ASM_REWRITE_TAC[]]]);;

(* ra105_sM0 (a value): iaavoid.ml, class A. *)
(* The form for the trivial character; the head adapts it. *)

let ml_iac_ra105_sM0 =
  "cohcarrier_tw_char_quotient (r:R ring) p N Tp Q S (k:K ring) alg \
    (th:num+int->K) (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
      (\\d. ring_1 r)";;

(* ra105_dginst (a value): iaavoid.ml, class K. *)

let ml_iac_ra105_dginst = USE_THEN "fqh" (fun fqh -> USE_THEN "fql" (fun fql ->
  let Z = rand(rand(rator(concl fqh))) and G0 = lhand(rand(rator(concl fqh)))
    in
  let ez = rator(rator(rhs(rand(snd(strip_forall(concl fql)))))) in
  MP_TAC(BETA_RULE(ISPECL [`r:R ring`; `Rinf:C ring`; G0;
    ml_iac_ra105_t ("e':C->(" ^ ml_iac_ra105_X ^ "->bool)->(" ^ ml_iac_ra105_X
      ^ "->bool)");
      `iota:R->C`;
    `t:num->C`; `tb:(num->num)->C`; `rr:num`; `p:num`; `e:num->num`;
    `E:(num->num)->bool`; ml_iac_ra105_t ("v:num->" ^ ml_iac_ra105_X ^
      "->bool"); `nn:num`;
      Z; ez;
    ml_iac_ra105_t ("fq:(" ^ ml_iac_ra105_X ^ "->bool)->(" ^ ml_iac_ra105_X ^
      "->bool)");
    `integer_mod_ring(cohcarrier_tw_level N Q)`;
    `group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q`;
      `gb:(num->num)->int`;
    ml_iac_ra105_t ("\\(d:int) (y:" ^ ml_iac_ra105_X ^ "->bool). SND(" ^
      ml_iac_ra105_sM0 ^ ") (("
      ^ ml_iac_ra105_sfr ^
      ") (poly_var r (INR d))) y")] ML_IAC_RA105_DIM_GEN))));;

(* ra105_lin (a value): iaavoid.ml, class K. *)

let ml_iac_ra105_lin =
  MAP_EVERY X_GEN_TAC [`c:R`; ml_iac_ra105_t ("x:" ^ ml_iac_ra105_X ^
    "->bool")] THEN
    STRIP_TAC THEN
  MP_TAC(SPECL [`c:R`; ml_iac_ra105_t ("x:" ^ ml_iac_ra105_X ^ "->bool")]
    (ASSUME (ml_iac_ra105_t
    ("!c y. c IN ring_carrier (r:R ring) /\\ y IN group_carrier(FST(" ^
      ml_iac_ra105_sM0 ^
     ")) ==> (e':C->(" ^ ml_iac_ra105_X ^ "->bool)->(" ^ ml_iac_ra105_X ^
       "->bool)) ((iota:R->C) c) y = SND(" ^
     ml_iac_ra105_sM0 ^ ") ((" ^ ml_iac_ra105_sfr ^ ") (poly_const r c)) y"))))
       THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
    SUBST1_TAC] THEN
  USE_THEN "fql" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ra105_zmod (a value): iaavoid.ml, class K. *)

let ml_iac_ra105_zmod =
  SUBGOAL_THEN `cohcarrier_tw_units p N Tp subgroup_of
    unit_group(integer_mod_ring N)`
    (LABEL_TAC "uN") THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
  ml_iac_ra105_mlfact `N:num` `cohcarrier_tw_units p N Tp`
    `thetabar:num+int->K`
    "mMN" THEN
  ml_iac_ra105_frac `N:num` `thetabar:num+int->K` ("fhN","fvN","fmN","f1N")
    THEN
  MP_TAC(BETA_RULE(ISPECL [ml_iac_ra105_t ml_iac_ra105_sAN; ml_iac_ra105_t
    ("FST(" ^ ml_iac_ra105_sMN ^
    ")");
    ml_iac_ra105_t ("SND(" ^ ml_iac_ra105_sMN ^ ")");
    ml_iac_ra105_t ("\\d:int. (" ^ ml_iac_ra105_sfrN ^
      ") (poly_var r (INR d))");
    `cohcarrier_tw_diamonds_at N Tp`;
    ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfrN ^
      ") (poly_const (r:R ring) (ring_1 r):(num+int->num)->R)")]
    ML_IAC_RA104_DIFF_SPAN)) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mMN" ACCEPT_TAC;
      X_GEN_TAC `d:int` THEN REWRITE_TAC[cohcarrier_tw_diamonds_at;
        IN_ELIM_THM] THEN
      STRIP_TAC THEN USE_THEN "fvN" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "f1N" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "csN")] THEN
  W(fun (_,w) -> let qm = rand(rand(rand w)) in
    MP_TAC(ISPECL [`r:R ring`; lhand qm; rand qm] MODULE_QUOTIENT_MODULE))
      THEN
  REWRITE_TAC[quotient_module] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC
    THENL
   [MP_TAC(ISPECL [`r:R ring`; ml_iac_ra105_t ml_iac_ra105_sAN;
      ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfrN ^
        ") o (poly_const (r:R ring):R->(num+int->num)->R)");
      ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sMN ^ ")"); ml_iac_ra105_t ("SND("
        ^ ml_iac_ra105_sMN ^ ")")]
      MODULE_RESTRICT_SCALARS) THEN
    REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "fhN" ACCEPT_TAC; USE_THEN "mMN" ACCEPT_TAC];
    USE_THEN "csN" (fun csn -> SUBST1_TAC(SYM csn) THEN
      MP_TAC(ISPECL [`r:R ring`; ml_iac_ra105_t ml_iac_ra105_sAN;
        ml_iac_ra105_t ("(" ^ ml_iac_ra105_sfrN ^
          ") o (poly_const (r:R ring):R->(num+int->num)->R)");
        ml_iac_ra105_t ("FST(" ^ ml_iac_ra105_sMN ^ ")"); ml_iac_ra105_t
          ("SND(" ^ ml_iac_ra105_sMN ^
          ")");
        lhs(concl csn)] SUBMODULE_RESTRICT_SCALARS)) THEN
    REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "fhN" ACCEPT_TAC;
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mMN" ACCEPT_TAC]];;

(* ra105_n6_dim: iaavoid.ml, class K. *)

let ML_IAC_RA105_N6_DIM = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (thetabar:num+int->K) (Rinf:C ring) (iota:R->C)
    (e':C->(((int^2^2->R)#((num+int->num)->R)->bool)->bool)->(((int^2^2->R)#
      ((num+int->num)->R)->bool)->bool)) (t:num->C) (tb:(num->num)->C) rr
        (e:num->num)
    (E:(num->num)->bool)
      (v:num->((int^2^2->R)#((num+int->num)->R)->bool)->bool) nn
        (gb:(num->num)->int).
  let M0 = cohcarrier_tw_char_quotient r p N Tp Q S k alg th
             (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d.
               ring_1 r)
  and fr = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg th
  and MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg thetabar
  and frN = cohcarrier_ml_at_frac r N S k alg thetabar in
  (~(N = 0) /\ ~(nproduct Q I = 0) /\ coprime(N,nproduct Q I) /\
     nproduct Tp I divides N /\ DISJOINT Tp Q /\
     (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
     (!v:num. v IN Tp ==> v divides N) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
          ==> th g IN ring_carrier k) /\
     (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k) /\
     isomorphic_module
      (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) S k alg th)
      (cohcarrier_tw_char_quotient r p N Tp Q S k alg th
         (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q) (\d. ring_1
           r),
       cohcarrier_ml_at r (cohcarrier_tw_level N Q)
         (cohcarrier_tw_units p (cohcarrier_tw_level N Q) ((Tp UNION Q) DIFF
           Q))
         S k alg th) /\
     (?f. module_isomorphism r
           ((FST(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg
                   thetabar),
             (\a. SND(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k
               alg
                        thetabar)
                    (cohcarrier_ml_at_frac r N S k alg thetabar
                       (poly_const r a)))),
            (FST(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                   (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp) S k
                     alg th),
             (\a. SND(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                        (cohcarrier_tw_units p (cohcarrier_tw_level N Q) Tp)
                        S k alg th)
                    (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k
                      alg th
                       (poly_const r a))))) f /\
          (!d x. d IN group_carrier(unit_group(integer_mod_ring
                        (cohcarrier_tw_level N Q))) /\
                 x IN group_carrier(FST(cohcarrier_ml_at r N
                        (cohcarrier_tw_units p N Tp) S k alg thetabar))
                 ==> f (SND(cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp)
                              S k alg thetabar)
                         (cohcarrier_ml_at_frac r N S k alg thetabar
                            (poly_var r (INR (d rem &N)))) x) =
                     SND(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
                           (cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                             Tp)
                           S k alg th)
                       (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k
                          alg th (poly_var r (INR d))) (f x)))) /\
  ~(ring_1 r = ring_0 r) /\
  module Rinf (FST M0,e') /\ ring_homomorphism (r,Rinf) iota /\
  (!i. i < rr ==> t i IN ring_carrier Rinf) /\
  (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
  (!bb x. x < rr
          ==> tb (\i. if i = x then bb i + 1 else bb i) =
              ring_mul Rinf (t x) (tb bb)) /\
  (!i x. i < rr /\ x IN group_carrier(FST M0)
         ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
  E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                     (!i. ~(i < rr) ==> be i = 0)} /\
  FINITE E /\ ~(p = 0) /\
  (!j. j < nn ==> v j IN group_carrier(FST M0)) /\
  (!x. x IN group_carrier(FST M0)
       ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier r)
                  /\
                x = group_sum (FST M0) (E CROSS {j:num | j < nn})
                     (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z))))) /\
  (!bb. tb bb = ring_product Rinf {i:num | i < rr}
                 (\i. ring_pow Rinf (t i) (bb i))) /\
  (!bb. gb bb IN
        group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))))
          /\
  (!bb. gb bb IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q) /\
  (!u. u IN group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N
    Q)))
       ==> ?hh dd be.
             hh IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION
               Q) /\
             dd IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp /\
             be IN E /\
             u = ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) hh
                  (ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) dd
                    (gb be))) /\
  (!be y. be IN E /\ y IN group_carrier(FST M0)
          ==> e' (tb be) y = SND M0 (fr (poly_var r (INR (gb be)))) y) /\
  (!c y. c IN ring_carrier r /\ y IN group_carrier(FST M0)
         ==> e' (iota c) y = SND M0 (fr (poly_const r c)) y)
  ==> module_dimension r
       (quotient_module (FST MLN,\c. SND MLN (frN (poly_const r c)))
         (group_carrier(subgroup_generated (FST MLN)
            {y | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                       x IN group_carrier(FST MLN) /\
                       y = group_mul (FST MLN)
                            (SND MLN (frN (poly_var r (INR d))) x)
                            (group_inv (FST MLN) x)}))) = nn`,
  (REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "inst" th THEN
    STRIP_ASSUME_TAC th)
    (CONJUNCTS_THEN2 (LABEL_TAC "r10") (CONJUNCTS_THEN2 (LABEL_TAC "modR")
     (CONJUNCTS_THEN2 (LABEL_TAC "iota") STRIP_ASSUME_TAC)))) THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP ML_IAC_RA105_PSIQ_INST) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `fq:(((int^2^2->R)#((num+int->num)->R)->bool)->bool)->(((int^2^2->R)#
      ((num+int->num)->R)->bool)->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "fqh") (CONJUNCTS_THEN2 (LABEL_TAC "fql")
      (CONJUNCTS_THEN2 (LABEL_TAC "fqon") (CONJUNCTS_THEN2 (LABEL_TAC "fqdq")
        (LABEL_TAC "fqker")))))) THEN
  SUBGOAL_THEN `~(cohcarrier_tw_level N Q = 0)` (LABEL_TAC "l0") THENL
   [REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0] THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  MP_TAC(SPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `S:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`] ML_IAC_RA99_M0_DM)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dm1") (CONJUNCTS_THEN2 (LABEL_TAC
    "dm2")
    (CONJUNCTS_THEN2 (LABEL_TAC "dm3") (LABEL_TAC "dm4"))))) THEN
  ml_iac_ra105_dginst THEN ANTS_TAC THENL
   [(REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) THENL
     [REWRITE_TAC[SUBSET; cohcarrier_tw_units; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
        MESON_TAC[];
      REWRITE_TAC[SUBSET; cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
        MESON_TAC[];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_MUL];
      ml_iac_ra105_zmod; ml_iac_ra105_lin];
    REWRITE_TAC[quotient_module] THEN DISCH_THEN ACCEPT_TAC]);;

(* ra106_has (a function): iaavoid.ml, class K. *)

let ml_iac_ra106_has c th = can (find_term (fun t -> is_const t &&
  fst(dest_const t)
  = c)) (concl th);;

(* ra106_q0rw (a value): iaavoid.ml, class K. *)

let ml_iac_ra106_q0rw = [cohcarrier_tw_level; NPRODUCT_CLAUSES; MULT_CLAUSES;
  UNION_EMPTY;
  DIFF_EMPTY; DIFF_EQ_EMPTY; ia_tw_theta; NOT_IN_EMPTY; ETA_AX;
    ML_IAC_RA106_U0;
    tw_set;
  ia_tw_alpha; FINITE_EMPTY; EMPTY_SUBSET; SUBSET_REFL; LE_REFL];;

(* ra106_z_nz: iaavoid.ml, class K. *)

let ML_IAC_RA106_Z_NZ = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
     ~(N = 0) /\ nproduct Tp I divides N /\
     (!v:num. v IN Tp ==> v divides N) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k) /\
     ia_modular_level r N S k alg thetabar /\
     ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar /\
     ia_tw_qold_hyp qb rb Sg r p N Tp S k alg thetabar
     ==> let MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg
                     thetabar
         and frN = cohcarrier_ml_at_frac r N S k alg thetabar in
         ~trivial_group(quotient_group (FST MLN)
            (group_carrier(subgroup_generated (FST MLN)
              {y | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                         x IN group_carrier(FST MLN) /\
                         y = group_mul (FST MLN)
                              (SND MLN (frN (poly_var r (INR d))) x)
                              (group_inv (FST MLN) x)})))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV)) THEN
  (FIRST_ASSUM(fun th -> MAP_EVERY (fun v -> ASSUME_TAC(REWRITE_RULE
    ml_iac_ra106_q0rw
    (CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPECL [`1:num`; `{}:num->bool`;
       `\q:num. ring_0 (k:K ring)`; v] (REWRITE_RULE[ia_tw_coinv_hyp] th)))))
    [`{}:num->bool`; `Tp:num->bool`])) THEN
  (FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE ml_iac_ra106_q0rw o
    CONV_RULE(TOP_DEPTH_CONV let_CONV) o
    SPECL [`1:num`; `{}:num->bool`; `\q:num. ring_0 (k:K ring)`] o
    REWRITE_RULE[ia_tw_qold_hyp])) THEN
  (MP_TAC(REWRITE_RULE ml_iac_ra106_q0rw (CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `{}:num->bool`;
     `S:num->bool`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`;
     `thetabar:num+int->K`] ML_IAC_RA105_PSIQ_INST)))) THEN
  ANTS_TAC THENL
  [(ASM_REWRITE_TAC[COPRIME_1; DISJOINT_EMPTY; ARITH_EQ]) THEN
   (FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN MATCH_MP_TAC
     MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
   (DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
   (SUBGOAL_THEN `~trivial_group(FST(cohcarrier_tw_char_quotient (r:R ring) p
     N Tp {} S
     (k:K ring) alg (thetabar:num+int->K) (cohcarrier_tw_diamonds_at N Tp)
       (\d. ring_1 r)))`
  MP_TAC THENL
 [FIRST_ASSUM(fun th -> if free_in `cohcarrier_tw_diamonds_at N
   (Tp:num->bool)` (concl th)
    then REWRITE_TAC[MATCH_MP ML_IAC_RA106_ISO_TRIV th] else NO_TAC) THEN
  UNDISCH_TAC `ia_modular_level (r:R ring) N S (k:K ring) alg
    (thetabar:num+int->K)` THEN
  REWRITE_TAC[ia_modular_level; trivial_group];
  ALL_TAC]) THEN
   (REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC) THEN
   (FIRST_ASSUM(MP_TAC o MATCH_MP ML_IAC_RA106_KER_TRIV) THEN DISCH_THEN
     MATCH_MP_TAC) THEN
   (REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC]) THEN
   (MP_TAC(REWRITE_RULE ml_iac_ra106_q0rw (CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `{}:num->bool`;
     `S:num->bool`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
       ML_IAC_RA99_M0_DM))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
   (REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d IN cohcarrier_tw_units p N (Tp:num->bool)` ASSUME_TAC THENL
  [MATCH_MP_TAC ML_IAC_RA106_DQ0 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RINV]])]);;

(* ra106_qx (a value): iaavoid.ml, class K. *)

let ml_iac_ra106_qx = FIRST_ASSUM(MP_TAC o check (is_exists o concl)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ra99_g4e: iaavoid.ml, class K. *)

let ML_IAC_RA99_G4E = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
   (Tp:num->bool) (Q:num->bool) (S:num->bool) (k:K ring)
    (alg:R->K) (thetabar:num+int->K) (n:num) (al:num->K) (Rinf:C ring)
      (iota:R->C)
    (e':C->(((int^2^2->R)#((num+int->num)->R)->bool)->bool)->(((int^2^2->R)#
      ((num+int->num)->R)->bool)->bool)) (t:num->C) (tb:(num->num)->C) rr
        (e:num->num)
    (E:(num->num)->bool)
      (v:num->((int^2^2->R)#((num+int->num)->R)->bool)->bool) nn
        (gb:(num->num)->int).
  let th = ia_tw_theta thetabar Q al in
  let M0 = cohcarrier_tw_char_quotient r p N Tp Q S k alg th
             (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) (\d.
               ring_1 r)
  and fr = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg th
  and MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg thetabar
  and frN = cohcarrier_ml_at_frac r N S k alg thetabar in
  ~(N = 0) /\ nproduct Tp I divides N /\ (!v:num. v IN Tp ==> v divides N) /\
  (!v:num. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
  (!q. q IN Q ==> coprime(q,N)) /\
  field k /\ ring_homomorphism (r,k) alg /\
  (!g. g IN cohcarrier_gens (cohcarrier_tw_level N Q) S
       ==> th g IN ring_carrier k) /\
  (!g. g IN cohcarrier_gens N S ==> thetabar g IN ring_carrier k) /\
  ia_modular_level r N S k alg thetabar /\
  ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar /\
  ia_tw_qold_hyp qb rb Sg r p N Tp S k alg thetabar /\
  1 <= n /\
  tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
  ~(ring_1 r = ring_0 r) /\
  module Rinf (FST M0,e') /\ ring_homomorphism (r,Rinf) iota /\
  (!i. i < rr ==> t i IN ring_carrier Rinf) /\
  (!bb. tb bb IN ring_carrier Rinf) /\ tb (\i:num. 0) = ring_1 Rinf /\
  (!bb x. x < rr
          ==> tb (\i. if i = x then bb i + 1 else bb i) =
              ring_mul Rinf (t x) (tb bb)) /\
  (!i x. i < rr /\ x IN group_carrier(FST M0)
         ==> e' (ring_pow Rinf (t i) (p EXP e i)) x = x) /\
  E = {be:num->num | (!i. i < rr ==> be i < p EXP e i) /\
                     (!i. ~(i < rr) ==> be i = 0)} /\
  FINITE E /\ ~(p = 0) /\
  (!j. j < nn ==> v j IN group_carrier(FST M0)) /\
  (!x. x IN group_carrier(FST M0)
       ==> ?!c. EXTENSIONAL (E CROSS {j:num | j < nn}) c /\
                (!z. z IN E CROSS {j:num | j < nn} ==> c z IN ring_carrier r)
                  /\
                x = group_sum (FST M0) (E CROSS {j:num | j < nn})
                     (\z. e' (iota (c z)) (e' (tb (FST z)) (v (SND z))))) /\
  (!bb. tb bb = ring_product Rinf {i:num | i < rr}
                 (\i. ring_pow Rinf (t i) (bb i))) /\
  (!bb. gb bb IN
        group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))))
          /\
  (!bb. gb bb IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q) /\
  (!u. u IN group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N
    Q)))
       ==> ?hh dd be.
             hh IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION
               Q) /\
             dd IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp /\
             be IN E /\
             u = ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) hh
                  (ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) dd
                    (gb be))) /\
  (!be y. be IN E /\ y IN group_carrier(FST M0)
          ==> e' (tb be) y = SND M0 (fr (poly_var r (INR (gb be)))) y) /\
  (!c y. c IN ring_carrier r /\ y IN group_carrier(FST M0)
         ==> e' (iota c) y = SND M0 (fr (poly_const r c)) y)
  ==> module_dimension r
       (quotient_module (FST MLN,\c. SND MLN (frN (poly_const r c)))
         (group_carrier(subgroup_generated (FST MLN)
            {y | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                       x IN group_carrier(FST MLN) /\
                       y = group_mul (FST MLN)
                            (SND MLN (frN (poly_var r (INR d))) x)
                            (group_inv (FST MLN) x)}))) = nn /\ ~(nn = 0)`,
  (REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tw_set] o
    check (fun th -> fst(strip_comb(concl th)) = `tw_set:A ring->K
      ring->((A->A)->K^2^2)->((A->bool)->bool)->num->num->(num->bool)->
        bool`))) THEN
  (SUBGOAL_THEN `~(nproduct Q I = 0) /\ coprime(N,nproduct Q I) /\ DISJOINT
    (Tp:num->bool) Q`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[NPRODUCT_EQ_0; COPRIME_NPRODUCT_EQ; I_THM] THEN REPEAT
    CONJ_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ASM_SMT_TAC[COPRIME_SYM];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime x /\ coprime(x,N) /\ x divides N` MP_TAC THENL
    [ASM_SIMP_TAC[]; MESON_TAC[PRIME_COPRIME_EQ]]];
   ALL_TAC]) THEN
  (FIRST_ASSUM(fun th -> MP_TAC(SPECL [`n:num`; `Q:num->bool`; `al:num->K`;
    `Q:num->bool`]
    (REWRITE_RULE[ia_tw_coinv_hyp] th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_UNION]; CONV_TAC(TOP_DEPTH_CONV
    let_CONV) THEN DISCH_TAC]) THEN
  (FIRST_ASSUM(fun th -> MP_TAC(SPECL [`n:num`; `Q:num->bool`; `al:num->K`]
    (REWRITE_RULE[ia_tw_qold_hyp] th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_TAC]) THEN
  (MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
     `S:num->bool`; `k:K ring`; `alg:R->K`; `ia_tw_theta
       (thetabar:num+int->K) Q al`;
     `thetabar:num+int->K`] ML_IAC_RA105_PSIQ_INST)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ml_iac_ra106_qx;
    DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC)]) THEN
  (MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
     `S:num->bool`; `k:K ring`; `alg:R->K`; `ia_tw_theta
       (thetabar:num+int->K) Q al`;
     `thetabar:num+int->K`; `Rinf:C ring`; `iota:R->C`;
     `e':C->(((int^2^2->R)#((num+int->num)->R)->bool)->bool)->(((int^2^2->R)#
       ((num+int->num)->R)->bool)->bool)`;
     `t:num->C`; `tb:(num->num)->C`; `rr:num`; `e:num->num`;
       `E:(num->num)->bool`;
     `v:num->((int^2^2->R)#((num+int->num)->R)->bool)->bool`; `nn:num`;
     `gb:(num->num)->int`] ML_IAC_RA105_N6_DIM)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ml_iac_ra106_qx;
    DISCH_TAC]) THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
   (ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R
     ring`; `p:num`;
     `N:num`; `Tp:num->bool`; `S:num->bool`; `k:K ring`; `alg:R->K`;
     `thetabar:num+int->K`] ML_IAC_RA106_Z_NZ)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]) THEN
  (FIRST_ASSUM(fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] ML_IAC_RA106_ONTO_TRIV) th)))) THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[trivial_group] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
   REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC
     `x:((int^2^2->R)#((num+int->num)->R)->bool)->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC
      `x:((int^2^2->R)#((num+int->num)->R)->bool)->bool` o check
        (ml_iac_ra106_has
        "group_sum")) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> concl th = `(nn:num) = 0`)) THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; CROSS_EMPTY; GROUP_SUM_CLAUSES_EXISTS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]));;

the_interface := ml_q_iacore_saved_interface;;
type_invention_error := ml_q_iacore_saved_tie;;
