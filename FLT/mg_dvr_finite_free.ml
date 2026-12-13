(* ========================================================================= *)
(* A complete discrete valuation ring of characteristic 0 with finite        *)
(* residue field of characteristic p is a finite free module over the p-adic *)
(* integers.                                                                 *)
(*                                                                           *)
(* Let r be a ring that is complete for an ideal j and h : r -> s an algebra *)
(* that is separated for an ideal k containing h(j) (the powers of k meet in *)
(* 0). If s / h(j) s is finite, then s is a finite r-algebra                 *)
(* (ADICALLY_COMPLETE_FINITE_QUOTIENT_FINITE_ALGEBRA): representatives of    *)
(* the finitely many classes span s modulo h(j) s, and the complete form of  *)
(* Nakayama's lemma (MODULE_NAKAYAMA_COMPLETE, Algebra/completelocal.ml)     *)
(* applies. If moreover r is a principal ideal domain, s an integral domain  *)
(* and h is injective, then s has no torsion over r and so is free on a      *)
(* finite basis (ADICALLY_COMPLETE_PID_FINITE_QUOTIENT_FINITE_FREE, by       *)
(* PID_TORSION_FREE_FREE of Library/pidmodules.ml).                          *)
(*                                                                           *)
(* A homomorphism of a discrete valuation ring into an integral domain that  *)
(* does not kill a uniformizer is injective                                  *)
(* (DVR_RING_HOMOMORPHISM_MONOMORPHISM).                                     *)
(*                                                                           *)
(* The instance: a discrete valuation ring O, complete for its maximal ideal *)
(* j, with O/j finite, of characteristic 0 and with p in j. Every            *)
(* homomorphism i0 of the p-adic integers into O is injective, and O has a   *)
(* finite basis as a module over the p-adic integers through i0              *)
(* (COMPLETE_DVR_PADIC_FINITE_FREE): the ideal p O is a power of j, so O/pO  *)
(* is finite.                                                                *)
(*                                                                           *)
(* All of these are general lemmas.                                          *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "Algebra/completelocal.ml";;
needs "FLT/localfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/valuation_ring.ml";;
needs "FLT/idemtower.ml";;

let mg_dvr_finite_free_saved_interface = !the_interface;;
let mg_dvr_finite_free_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite algebras from finite quotients, over a complete ring.              *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_FINITE_QUOTIENT_FINITE_ALGEBRA = prove
 (`!r s (h:A->B) j k.
        ring_ideal r j /\ adically_complete r j /\
        ring_homomorphism (r,s) h /\
        ring_ideal s k /\ IMAGE h j SUBSET k /\
        (!x. x IN ring_carrier s /\ (!n. x IN ideal_pow s k n)
             ==> x = ring_0 s) /\
        FINITE(ring_carrier(quotient_ring s (ideal_generated s (IMAGE h j))))
        ==> finite_algebra (r,s) h`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "rj cj hh sk hjk sep fin" THEN
  ASM_REWRITE_TAC[finite_algebra] THEN
  REWRITE_TAC[algebra_module; finitely_generated_module] THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:A->B) j)` THEN
  SUBGOAL_THEN `ring_ideal s (J:B->bool) /\ J SUBSET k`
  (DESTRUCT_TAC "sJ Jk") THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `ring_carrier s:B->bool`]
    FINITE_QUOTIENT_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool`
   (DESTRUCT_TAC "ft ts reps")) THEN
  USE_THEN "hh" (LABEL_TAC "md" o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  EXISTS_TAC `t:B->bool` THEN
  CONJ_TAC THENL [USE_THEN "ft" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_NAKAYAMA_COMPLETE THEN EXISTS_TAC `j:A->bool` THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [(* The powers of j s meet in 0: they lie in the powers of k. *)
    MP_TAC(GEN `n:num` (ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `n:num`]
     IDEAL_POW_ALGEBRA_MODULE)) THEN
    ASM_REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "xn") THEN USE_THEN "sep" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "xn" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[IDEAL_POW_0];
        X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `k:B->bool`; `n:num`]
          IDEAL_POW_MONO) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xn" MATCH_ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  (* The span of the representatives and j s together are all of s. *)
  REMOVE_THEN "sep" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `module_ideal_product r
      (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x)) j
      (ring_carrier s) = J`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `1`]
      IDEAL_POW_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module; module_ideal_pow; FST;
                    RING_ADDITIVE_GROUP] THEN
    USE_THEN "rj" (fun th -> REWRITE_TAC[MATCH_MP IDEAL_POW_1 th]) THEN
    USE_THEN "sJ" (fun th -> REWRITE_TAC[MATCH_MP IDEAL_POW_1 th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM;
              RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_additive_group s:B group`;
        `\(a:A) (x:B). ring_mul s (h a) x`; `t:B->bool`]
       MODULE_SPAN_SUBSET) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "reps" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:B) IN ring_carrier s`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`y:B`; `ring_sub s x y:B`] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [USE_THEN "ts" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r d a) = d:B`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_additive_group s:B group`;
      `\(a:A) (x:B). ring_mul s (h a) x`; `t:B->bool`]
     MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The same over a principal ideal domain, for an integral domain s and an   *)
(* injective h: no torsion, so s is free on a finite basis.                  *)

let ADICALLY_COMPLETE_PID_FINITE_QUOTIENT_FINITE_FREE = prove
 (`!r s (h:A->B) j k.
        PID r /\ ring_ideal r j /\ adically_complete r j /\
        integral_domain s /\ ring_monomorphism (r,s) h /\
        ring_ideal s k /\ IMAGE h j SUBSET k /\
        (!x. x IN ring_carrier s /\ (!n. x IN ideal_pow s k n)
             ==> x = ring_0 s) /\
        FINITE(ring_carrier(quotient_ring s (ideal_generated s (IMAGE h j))))
        ==> ?b. FINITE b /\ module_basis r (algebra_module (r,s) h) b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pid rj cj dom mono sk hjk sep fin" THEN
  USE_THEN "mono" (LABEL_TAC "hh" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `k:B->bool`]
    ADICALLY_COMPLETE_FINITE_QUOTIENT_FINITE_ALGEBRA) THEN
  ASM_REWRITE_TAC[finite_algebra] THEN DISCH_THEN(LABEL_TAC "fg") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(algebra_module (r:A ring,s:B ring) h)`;
    `SND(algebra_module (r:A ring,s:B ring) h)`] PID_TORSION_FREE_FREE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "hh" (fun th -> ASM_REWRITE_TAC[MATCH_MP MODULE_ALGEBRA_MODULE th])
  THEN
  REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP;
              EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier s /\ ~(h c = ring_0 s)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        USE_THEN "mono" (MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
        DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`s:B ring`; `(h:A->B) c`; `x:B`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain];
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of a discrete valuation ring into an integral domain that  *)
(* does not kill a uniformizer is injective: every nonzero element divides a *)
(* power of the uniformizer.                                                 *)
(* ------------------------------------------------------------------------- *)

let DVR_RING_HOMOMORPHISM_MONOMORPHISM = prove
 (`!r s (f:A->B) q.
        DVR r /\ maximal_ideal r (ideal_generated r {q}) /\
        q IN ring_carrier r /\
        integral_domain s /\ ring_homomorphism (r,s) f /\
        ~(f q = ring_0 s)
        ==> ring_monomorphism (r,s) f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A`; `x:A`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `f:A->B`)))) THEN
  SUBGOAL_THEN `(f:A->B) d IN ring_carrier s /\ f q IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The instance: a complete discrete valuation ring of characteristic 0 with *)
(* finite residue field and p in its maximal ideal, as an algebra over the   *)
(* p-adic integers.                                                          *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_PADIC_FINITE_FREE = prove
 (`!p (O:A ring) j i0.
        prime p /\ DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
        ring_of_num O p IN j /\
        ring_homomorphism (padic_integer_ring p,O) i0
        ==> ring_monomorphism (padic_integer_ring p,O) i0 /\
            ?b. FINITE b /\
                module_basis (padic_integer_ring p)
                 (algebra_module (padic_integer_ring p,O) i0) b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pp dvr mj cj fin ch pj hi" THEN
  USE_THEN "pp" (STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p) /\
    (i0:(num->int->bool)->A) (padic_integer_map p (&p)) = ring_of_num O p`
  (DESTRUCT_TAC "Pin iP") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING;
                   IN_UNIV];
      MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                     `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN
      REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "hi" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  ABBREV_TAC `P = padic_integer_map p (&p)` THEN
  ABBREV_TAC `jp = ideal_generated (padic_integer_ring p)
                     {P:num->int->bool}` THEN
  SUBGOAL_THEN
   `integral_domain (O:A ring) /\ noetherian_ring O /\ ring_ideal O j /\
    PID(padic_integer_ring p) /\ ring_ideal (padic_integer_ring p) jp`
  (DESTRUCT_TAC "dom noe ij pid ijp") THENL
   [EXPAND_TAC "jp" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING;
                  MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (O:A ring) p = ring_0 O)`
  (LABEL_TAC "pnz") THENL
   [USE_THEN "ch" (fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    USE_THEN "pp" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (padic_integer_ring p,(O:A ring)) i0`
  (LABEL_TAC "mono") THENL
   [MATCH_MP_TAC DVR_RING_HOMOMORPHISM_MONOMORPHISM THEN
    EXISTS_TAC `P:num->int->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (i0:(num->int->bool)->A) jp SUBSET j`
  (LABEL_TAC "ijs") THENL
   [SUBGOAL_THEN
     `(jp:(num->int->bool)->bool) SUBSET
      {x | x IN ring_carrier(padic_integer_ring p) /\
           (i0:(num->int->bool)->A) x IN j}`
    MP_TAC THENL
     [EXPAND_TAC "jp" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_HOMOMORPHIC_PREIMAGE] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (O:A ring) /\ (!n. x IN ideal_pow O j n)
        ==> x = ring_0 O`
  (LABEL_TAC "sep") THENL
   [MP_TAC(ISPECL [`O:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (O:A ring)
      (ideal_generated O (IMAGE (i0:(num->int->bool)->A) jp))))`
  (LABEL_TAC "fq") THENL
   [MP_TAC(ISPECL
     [`O:A ring`; `j:A->bool`;
      `ideal_generated (O:A ring) (IMAGE (i0:(num->int->bool)->A) jp)`]
     DVR_IDEAL_MAXIMAL_POW) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_of_num (O:A ring) p IN
        ideal_generated O (IMAGE (i0:(num->int->bool)->A) jp)`
      MP_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[SUBSET_TRANS; RING_IDEAL_IMP_SUBSET];
          REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `P:num->int->bool` THEN
          USE_THEN "iP" (fun th -> REWRITE_TAC[th]) THEN
          EXPAND_TAC "jp" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
          ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
        ASM_REWRITE_TAC[IN_SING]];
      DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
      MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "mono" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_PID_FINITE_QUOTIENT_FINITE_FREE THEN
  MAP_EVERY EXISTS_TAC [`jp:(num->int->bool)->bool`; `j:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_dvr_finite_free_saved_interface;;
type_invention_error := mg_dvr_finite_free_saved_tie;;
