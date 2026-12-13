(* ========================================================================= *)
(* Modularity lifting, the primes q other than p: THE CORRECTED HEAD OF THE  *)
(* IHARA-AVOIDANCE ROUTE (the level-lowering step at a prime q = 1 mod p).   *)
(*                                                                           *)
(*   ML_IA_HEAD   the statement of IHARA_AVOIDANCE_LEVEL_LOWERING of         *)
(*                FLT/iaavoid.ml with its hypothesis ia4_tw_exists_hyp       *)
(*                (which contradicts the others) replaced by                 *)
(*                ml_ia_psi_rep_hyp and six conditions on a character psi    *)
(*                of the diamonds at Tp, and its hypothesis                  *)
(*                ia_tw_steinberg_hyp by ml_ia_steinberg_hyp (the same text  *)
(*                with the index of the diamond in its determinant clause    *)
(*                reduced modulo the level; FLT/ml_q_defs.ml): a             *)
(*                residual eigensystem that is modular of level N is         *)
(*                modular of level N DIV v0.                                 *)
(*                                                                           *)
(* THE ARGUMENT. Suppose the eigensystem is not modular of level N DIV v0.   *)
(* For every n the hypothesis gives a Taylor-Wiles set Q of level n + 1, a   *)
(* homomorphism h of the slices ring Rinf into the Hecke ring of the         *)
(* psi-quotient MP of the Taylor-Wiles module (the quotient on which the     *)
(* diamonds at Tp act by psi), preimages of the diamonds at Q, and a Hecke   *)
(* polynomial P of the discriminant of a Frobenius at v0 with h Dc = u P.    *)
(*  - MP is a module over Rinf through h (ML_IA_OP_MODULE, ML_IA_RINF_ABS,   *)
(*    ML_IA_RINF); the diamonds at Q and their inverses have preimages, so   *)
(*    there is a local homomorphism hs of the power series ring J in rr      *)
(*    variables to Rinf through which 1 + y_i acts as the i-th diamond       *)
(*    (ML_IA_HS_DATA: no surjectivity of h is needed).                       *)
(*  - MP has a basis over the group ring of the diamonds at Q                *)
(*    (ML_PSI_QUOTIENT_BASIS, ML_IA_QB), so it is free over J modulo an      *)
(*    ideal inside the n-th power of the maximal ideal (the lemma            *)
(*    ML_IAC_RA98_G4); its rank is the rank n0 of the level N                *)
(*    (ML_IA_RANK, from ML_IAC_RA99_G4E applied to the                       *)
(*    trivial-character quotient as a module over the polynomial ring).      *)
(*  - The supposition makes the module of level N DIV v0 zero                *)
(*    (ML_IAC_RA82_STEPC_LOWERED); then ml_ia_steinberg_hyp gives P M0       *)
(*    inside lam M0 on the trivial-character quotient M0                     *)
(*    (ML_IAC_RA82_STEPD), hence P MP inside lam MP because psi is 1         *)
(*    modulo lam (ML_PSI_QUOTIENT_LAM), hence Dc MP inside lam MP            *)
(*    (ML_IA_DCLAUSE). These are the patching data (ML_IA_PATCH).            *)
(*  - The core lemma ML_IAC_RA70_IA (patching and the determinant            *)
(*    trick over the domain Rinf) gives Dc^n0 in lam Rinf, against           *)
(*    SCALAR_SLICES_DISC_NOT_NILPOTENT.                                      *)
(* The conditions on psi (values in r, a function of the residue modulo the  *)
(* product of Tp, multiplicative on the integers prime to it, of p-power     *)
(* order, 1 modulo lam) make psi a character of the diamonds at Tp of every  *)
(* Taylor-Wiles level that is trivial on the classes of order prime to p     *)
(* (ML_IA_PSI_DIAMONDS).                                                     *)
(*                                                                           *)
(* The first section is general: quotient modules, modules over a ring of    *)
(* operators, the abstract form of the module over Rinf. ML_IA_OP_DIAM,      *)
(* ML_IA_TB_MULT, ML_IA_TB_DIAM and ML_IA_FR_CARRIER are local lemmas of the *)
(* head of FLT/iaavoid.ml (ra94_op_diam, ra93_tb_mult, ra94_tb_diam,         *)
(* ra94_fr_carrier), copied with their proofs.                               *)
(*                                                                           *)
(* NEEDS. FLT/ml_q_iacore.ml: the local lemmas of the head of                *)
(* FLT/iaavoid.ml at top level (ML_IAC_RA70_IA, ML_IAC_RA98_G4,              *)
(* ML_IAC_RA99_G4E and others); it loads FLT/iaavoid.ml (the constants       *)
(* ia_tw_free_hyp, ia_tw_coinv_hyp, ia_tw_qold_hyp, ia_modular_level).       *)
(* FLT/ml_q_psiquot.ml: ML_PSI_QUOTIENT_BASIS, ML_PSI_QUOTIENT_LAM.          *)
(* FLT/ml_q_defs.ml: the constants ml_ia_psi_rep_hyp and                     *)
(* ml_ia_steinberg_hyp. No new constant.                                     *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_q_iahead_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_q_iacore.ml";;
needs "FLT/ml_q_psiquot.ml";;
needs "FLT/ml_q_defs.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_q_iahead_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* Abbreviations for the three long types of the Hecke side (parsing only;   *)
(* they are removed at the end of the file): an element of the Taylor-Wiles  *)
(* module M'_Q, an element of a quotient of it (a coset), an element of the  *)
(* localized polynomial ring that acts on both.                              *)

new_type_abbrev("mlia_ml",`:(int^2^2->R)#((num+int->num)->R)->bool`);;
new_type_abbrev("mlia_mp",
 `:((int^2^2->R)#((num+int->num)->R)->bool)->bool`);;
new_type_abbrev("mlia_ar",
 `:((num+int->num)->R)#((num+int->num)->R)->bool`);;

(* The first conjuncts of a hypothesis become assumptions with the given     *)
(* labels; the last label takes what is left.                                *)

let ml_ia_label_conjuncts (ls:string list) : thm_tactic =
  let rec split n th =
    if n <= 1 then [th] else CONJUNCT1 th :: split (n - 1) (CONJUNCT2 th) in
  fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
                      (zip ls (split (length ls) th));;

(* Each conjunct of the goal is closed by an assumption, by an instance of   *)
(* an assumption, or by one of the given tactics.                            *)

let ml_ia_conjs_tac (tacs:tactic list) : tactic =
  REPEAT CONJ_TAC THEN
  FIRST([FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC] @
        map (fun t -> t THEN NO_TAC) tacs);;

(* The hypothesis of the given head constant among the assumptions.          *)

let ml_ia_hyp_tac (name:string) (ttac:thm_tactic) : tactic =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = name
        with Failure _ -> false)
    then ttac th else NO_TAC);;

(* ========================================================================= *)
(* General lemmas (no constant of the Hecke side).                           *)
(* ========================================================================= *)

(* Unique existence transported along an equality of the two sums.           *)

let ML_IA_EXISTS_UNIQUE_CONG = prove
 (`!(Xs:A->bool) (P:A->bool) (s1:A->B) (s2:A->B) (x:B).
        (!c. P c ==> s1 c = s2 c)
        ==> (?!c. Xs c /\ P c /\ x = s2 c) ==> (?!c. Xs c /\ P c /\ x = s1 c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
  ASM_SMT_TAC[]);;

(* An element of a ring with two coprime exponents is 1.                     *)

let ML_IA_RING_POW_COPRIME = prove
 (`!(r:A ring) x m n.
        x IN ring_carrier r /\ coprime(m,n) /\
        ring_pow r x m = ring_1 r /\ ring_pow r x n = ring_1 r
        ==> x = ring_1 r`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 1` THENL
   [UNDISCH_TAC `ring_pow r (x:A) n = ring_1 r` THEN
    ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `n:num`] COPRIME_BEZOUT_STRONG) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `w:num`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_pow r (x:A)`) THEN
  ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ADD; RING_POW_ONE; RING_POW_1;
               RING_MUL_LID] THEN
  MESON_TAC[]);;

(* Powers of an integer congruent to 1.                                      *)

let ML_IA_CONG_POW_ONE = prove
 (`!n (x:int) c. (x == &1) (mod n) ==> (x pow c == &1) (mod n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:num` o MATCH_MP INT_CONG_POW) THEN
  REWRITE_TAC[INT_POW_ONE]);;

(* If for every prime v of a finite set some power of d with an exponent     *)
(* prime to p is 1 modulo v, then one such power is 1 modulo the product.    *)

let ML_IA_POW_CONG_NPRODUCT = prove
 (`!p (d:int) s.
        FINITE s
        ==> (!v. v IN s
                 ==> prime v /\
                     ?c. coprime(c,p) /\ (d pow c == &1) (mod &v))
            ==> ?c. coprime(c,p) /\ (d pow c == &1) (mod &(nproduct s I))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY; I_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `1` THEN REWRITE_TAC[COPRIME_1; INT_POW_1] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c1:num` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c1 * c2:num` THEN ASM_REWRITE_TAC[COPRIME_LMUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b z:int. coprime(a,b) /\ (z == &1) (mod a) /\ (z == &1) (mod b)
                ==> (z == &1) (mod (a * b))`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[];
    REWRITE_TAC[GSYM INT_POW_POW] THEN MATCH_MP_TAC ML_IA_CONG_POW_ONE THEN
    ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM INT_POW_POW] THEN
    MATCH_MP_TAC ML_IA_CONG_POW_ONE THEN ASM_REWRITE_TAC[]]);;

(* A map psi on the integers that is multiplicative on the integers prime    *)
(* to m takes powers to powers.                                              *)

let ML_IA_PSI_POW = prove
 (`!(r:R ring) (psi:int->R) (m:int).
        psi (&1) = ring_1 r /\
        (!d d'. coprime(d,m) /\ coprime(d',m)
                ==> psi (d * d') = ring_mul r (psi d) (psi d'))
        ==> !d n. coprime(d,m) ==> psi (d pow n) = ring_pow r (psi d) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[INT_POW; ring_pow] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[INT_COPRIME_LPOW]);;

(* What a module epimorphism says, for modules given as pairs.               *)

let ML_IA_MODULE_EPIMORPHISM = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (M':C group#(A->C->C)) (f:B->C).
        module_epimorphism r (M,M') f
        ==> (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> f (SND M a x) = SND M' a (f x)) /\
            IMAGE f (group_carrier(FST M)) = group_carrier(FST M')`,
  REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism; module_homomorphism;
              group_epimorphism; FST; SND] THEN
  MESON_TAC[]);;

(* The quotient of a module by a submodule: it is a module, its elements     *)
(* are the cosets, the action is the action on representatives, and two      *)
(* scalars with the same action on the module have the same action on the    *)
(* quotient.                                                                 *)

let ML_IA_QUOTIENT_MODULE_FACTS = prove
 (`!(r:A ring) (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module r (quotient_module M n) /\
            abelian_group (FST(quotient_module M n)) /\
            (!y. y IN group_carrier(FST M)
                 ==> right_coset (FST M) n y IN
                     group_carrier(FST(quotient_module M n))) /\
            (!x. x IN group_carrier(FST(quotient_module M n))
                 ==> ?y. y IN group_carrier(FST M) /\
                         x = right_coset (FST M) n y) /\
            (!a y. a IN ring_carrier r /\ y IN group_carrier(FST M)
                   ==> SND(quotient_module M n) a (right_coset (FST M) n y) =
                       right_coset (FST M) n (SND M a y)) /\
            (!a a' x. (!y. y IN group_carrier(FST M)
                           ==> SND M a y = SND M a' y) /\
                      x IN group_carrier(FST(quotient_module M n))
                      ==> SND(quotient_module M n) a x =
                          SND(quotient_module M n) a' x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (quotient_module (G:B group,e:A->B->B) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
     MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ML_IA_MODULE_EPIMORPHISM) THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act") (LABEL_TAC "img")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST(quotient_module (G:B group,e:A->B->B) n)`;
      `SND(quotient_module (G:B group,e:A->B->B) n)`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B->bool` THEN USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "act" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ML_IAC_RA83_QUOTIENT_CONG THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

(* Operators dx d, d a unit of a ring Zr, that act multiplicatively on a     *)
(* module and trivially for d in H, do so on every quotient of the module.   *)

let ML_IA_QUOTIENT_DIAM = prove
 (`!(Ar:P ring) (M:B group#(P->B->B)) n (Zr:D ring) (H:D->bool) (dx:D->P).
        module Ar M /\ submodule Ar M n /\
        (!d. ring_unit Zr d ==> dx d IN ring_carrier Ar) /\
        (!d d' y. ring_unit Zr d /\ ring_unit Zr d' /\
                  y IN group_carrier(FST M)
                  ==> SND M (dx d') (SND M (dx d) y) =
                      SND M (dx (ring_mul Zr d d')) y) /\
        (!u y. u IN H /\ y IN group_carrier(FST M) ==> SND M (dx u) y = y) /\
        (!u. u IN H ==> ring_unit Zr u)
        ==> (!d d' x. ring_unit Zr d /\ ring_unit Zr d' /\
                      x IN group_carrier(FST(quotient_module M n))
                      ==> SND(quotient_module M n) (dx d')
                            (SND(quotient_module M n) (dx d) x) =
                          SND(quotient_module M n)
                            (dx (ring_mul Zr d d')) x) /\
            (!u x. u IN H /\ x IN group_carrier(FST(quotient_module M n))
                   ==> SND(quotient_module M n) (dx u) x = x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["mod"; "sub"; "dxc"; "dxm"; "dxh"; "hu"]) THEN
  MP_TAC(ISPECL [`Ar:P ring`; `M:B group#(P->B->B)`; `n:B->bool`]
     ML_IA_QUOTIENT_MODULE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ml_ia_label_conjuncts ["qm"; "qab"; "qc"; "qs"; "qa"; "qg"]) THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier Ar /\ y IN group_carrier(FST M)
          ==> SND (M:B group#(P->B->B)) a y IN group_carrier(FST M)`
  (LABEL_TAC "sm") THENL
   [MP_TAC(ISPECL [`Ar:P ring`; `FST(M:B group#(P->B->B))`;
                   `SND(M:B group#(P->B->B))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:D`; `d':D`; `x:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "qs" (MP_TAC o SPEC `x:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `(dx:D->P) d IN ring_carrier Ar /\ dx d' IN ring_carrier Ar /\
      dx (ring_mul Zr d d') IN ring_carrier Ar`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "dxc" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (M:B group#(P->B->B)) (dx (d:D)) y IN group_carrier(FST M)`
    ASSUME_TAC THENL
     [USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "qa" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "dxm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:D`; `x:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "qs" (MP_TAC o SPEC `x:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(dx:D->P) u IN ring_carrier Ar` ASSUME_TAC THENL
     [USE_THEN "dxc" MATCH_MP_TAC THEN USE_THEN "hu" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "qa" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "dxh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Two units u, u' with u / u' in H give the same operator.                  *)

let ML_IA_DIAM_CLASS = prove
 (`!(Ar:P ring) (M:B group#(P->B->B)) (Zr:D ring) (H:D->bool) (dx:D->P)
    u u' y.
        module Ar M /\
        (!d. ring_unit Zr d ==> dx d IN ring_carrier Ar) /\
        (!d d' y. ring_unit Zr d /\ ring_unit Zr d' /\
                  y IN group_carrier(FST M)
                  ==> SND M (dx d') (SND M (dx d) y) =
                      SND M (dx (ring_mul Zr d d')) y) /\
        (!u y. u IN H /\ y IN group_carrier(FST M) ==> SND M (dx u) y = y) /\
        ring_unit Zr u /\ ring_unit Zr u' /\
        ring_mul Zr u (ring_inv Zr u') IN H /\ y IN group_carrier(FST M)
        ==> SND M (dx u) y = SND M (dx u') y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["mod"; "dxc"; "dxm"; "dxh"; "u"; "u'"; "hh"; "y"]) THEN
  SUBGOAL_THEN `ring_unit Zr (ring_mul Zr (u:D) (ring_inv Zr u'))`
  (LABEL_TAC "hu") THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (M:B group#(P->B->B)) (dx (u':D)) y IN group_carrier(FST M)`
  (LABEL_TAC "y'") THENL
   [MP_TAC(ISPECL [`Ar:P ring`; `FST(M:B group#(P->B->B))`;
                   `SND(M:B group#(P->B->B))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dxc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `SND (M:B group#(P->B->B)) (dx (ring_mul Zr (u:D) (ring_inv Zr u')))
        (SND M (dx u') y)` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "dxh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "dxm" (MP_TAC o SPECL
   [`u':D`; `ring_mul Zr (u:D) (ring_inv Zr u')`; `y:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r (u:A) u' w. u IN ring_carrier r /\ u' IN ring_carrier r /\
                   w IN ring_carrier r /\ ring_mul r u' w = ring_1 r
                   ==> u = ring_mul r u' (ring_mul r u w)`) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]);;

(* ra94_op_diam: iaavoid.ml, the local lemma. *)

let ML_IA_OP_DIAM = prove
 (`!(Ar:B ring) (Vg:G group) (e:B->G->G) (gens:J->bool) (op:J->G->G) (c:J->B)
    (U:D group) (H:D->bool) (x:D->B).
     module Ar (Vg,e) /\
     (!gn. gn IN gens ==> c gn IN ring_carrier Ar /\ op gn = e (c gn)) /\
     (!d. d IN group_carrier U ==> x d IN ring_carrier Ar) /\
     H subgroup_of U /\ abelian_group U /\
     (!d d' y. d IN group_carrier U /\ d' IN group_carrier U /\
               y IN group_carrier Vg
               ==> e (x d') (e (x d) y) = e (x (group_mul U d d')) y) /\
     (!u y. u IN H /\ y IN group_carrier Vg ==> e (x u) y = y)
     ==> let Tr = cohcarrier_heckedata_op_subalgebra Ar (Vg,e) gens op
         and dm = \d. RESTRICTION (group_carrier Vg) (e (x d)) in
         (!d. d IN group_carrier U ==> dm d IN ring_carrier Tr) /\
         (!u. u IN H ==> dm u = ring_1 Tr) /\
         (!d d'. d IN group_carrier U /\ d' IN group_carrier U
                 ==> ring_mul Tr (dm d) (dm d') = dm (group_mul U d d')) /\
         (!d. d IN group_carrier U ==> ring_unit Tr (dm d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`Ar:B ring`; `Vg:G group`; `e:B->G->G`; `gens:J->bool`;
                 `op:J->G->G`; `c:J->B`] ML_IAC_RA83_OP_SUB_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(BETA_RULE(REWRITE_RULE[ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] th))) ASSUME_TAC) THEN
  SUBGOAL_THEN `!u. u IN H
                    ==> RESTRICTION (group_carrier Vg) ((e:B->G->G) (x(u:D))) =
                        RESTRICTION (group_carrier Vg) (e (ring_1 Ar))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!d d'. d IN group_carrier U /\ d' IN group_carrier U
                    ==> RESTRICTION (group_carrier Vg) ((e:B->G->G)
                          (ring_mul Ar (x(d:D)) (x d'))) =
                        RESTRICTION (group_carrier Vg) (e (x(group_mul U d
                          d')))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:G` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]) THEN
    SUBGOAL_THEN `group_mul (U:D group) d' d = group_mul U d d'` (SUBST1_TAC
      o SYM)
    THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id (U:D group) IN H` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:D. d IN group_carrier U
       ==> RESTRICTION (group_carrier Vg) ((e:B->G->G) (x d)) IN
           ring_carrier(cohcarrier_heckedata_op_subalgebra (Ar:B ring)
             (Vg,(e:B->G->G)) (gens:J->bool) (op:J->G->G))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:D. u IN H
       ==> RESTRICTION (group_carrier Vg) ((e:B->G->G) (x u)) =
           ring_1(cohcarrier_heckedata_op_subalgebra (Ar:B ring)
             (Vg,(e:B->G->G)) (gens:J->bool) (op:J->G->G))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d d':D. d IN group_carrier U /\ d' IN group_carrier U
       ==> ring_mul(cohcarrier_heckedata_op_subalgebra (Ar:B ring)
         (Vg,(e:B->G->G)) (gens:J->bool) (op:J->G->G))
             (RESTRICTION (group_carrier Vg) ((e:B->G->G) (x d)))
             (RESTRICTION (group_carrier Vg) (e (x d'))) =
           RESTRICTION (group_carrier Vg) (e (x(group_mul U d d')))`
             ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `RESTRICTION (group_carrier Vg) ((e:B->G->G)
                          (ring_mul Ar (x(d:D)) (x d')))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:D` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
  ASM_SIMP_TAC[] THEN
  EXISTS_TAC `RESTRICTION (group_carrier Vg) ((e:B->G->G) (x(group_inv U
    (d:D))))` THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV]);;

(* ra93_tb_mult: iaavoid.ml, the local lemma. *)

let ML_IA_TB_MULT = prove
 (`!(Tr:B ring) (G:(num->num)->B) (rr:num).
     (!b. G b IN ring_carrier Tr) /\ G (\i:num. 0) = ring_1 Tr /\
     (!b x. x < rr
            ==> G (\i:num. if i = x then b i + 1 else b i) =
                ring_mul Tr (G ((\i:num. if i = x then 1 else 0):num->num))
                  (G b))
     ==> !b. (!i. ~(i < rr) ==> b i = 0)
             ==> G b = ring_product Tr {i:num | i < rr}
                        (\i. ring_pow Tr (G ((\j:num. if j = i then 1 else
                          0):num->num)) (b i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Tr:B ring`; `\i:num. (G:(num->num)->B) (\j:num. if j = i
    then 1 else 0)`; `rr:num`]
         ML_IAC_RA93_TB) THEN
  ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n b. (!i. ~(i < rr) ==> b i = 0) /\ nsum {i:num | i < rr} b = n
          ==> (G:(num->num)->B) b =
              ring_product Tr {i:num | i < rr}
               (\i. ring_pow Tr (G (\j:num. if j = i then 1 else 0)) (b i))`
   (fun th -> MESON_TAC[th]) THEN
  (INDUCT_TAC THEN X_GEN_TAC `b:num->num` THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(SIMP_RULE[NSUM_EQ_0_IFF; FINITE_NUMSEG_LT; IN_ELIM_THM])
     THEN
    SUBGOAL_THEN `b = (\i:num. 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  SUBGOAL_THEN `?x. x < rr /\ ~((b:num->num) x = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ_0; IN_ELIM_THM; NOT_SUC]; ALL_TAC] THEN
  ABBREV_TAC `b' = \i:num. if i = x then b i - 1 else b i` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b':num->num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "b'" THEN BETA_TAC THEN
      COND_CASES_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`b:num->num`; `{i:num | i < rr}`; `x:num`] NSUM_DELETE)
      THEN
    MP_TAC(ISPECL [`b':num->num`; `{i:num | i < rr}`; `x:num`] NSUM_DELETE)
      THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    SUBGOAL_THEN `nsum ({i:num | i < rr} DELETE x) b' = nsum ({i:num | i <
      rr} DELETE x) b`
      SUBST1_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN EXPAND_TAC "b'" THEN SIMP_TAC[IN_DELETE];
       ALL_TAC] THEN
    EXPAND_TAC "b'" THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~((b:num->num) x = 0)` THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `b = (\i:num. if i = x then b' i + 1 else b' i)` SUBST1_TAC
    THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN EXPAND_TAC "b'" THEN
     BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((b:num->num) x
      = 0)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  BETA_TAC THEN ASM_SIMP_TAC[]);;

(* ra94_tb_diam: iaavoid.ml, the local lemma. *)

let ML_IA_TB_DIAM = prove
 (`!(Ri:C ring) (Tr:B ring) (h:C->B) (t:num->C) (rr:num) (G:(num->num)->B).
     ring_homomorphism(Ri,Tr) h /\
     (!i. i < rr ==> t i IN ring_carrier Ri /\
                     h (t i) = G ((\j:num. if j = i then 1 else 0):num->num))
                       /\
     (!b. G b IN ring_carrier Tr) /\ G (\i:num. 0) = ring_1 Tr /\
     (!b x. x < rr
            ==> G (\i:num. if i = x then b i + 1 else b i) =
                ring_mul Tr (G ((\i:num. if i = x then 1 else 0):num->num))
                  (G b))
     ==> !b. (!i. ~(i < rr) ==> b i = 0)
             ==> h (ring_product Ri {i:num | i < rr} (\i. ring_pow Ri (t i)
               (b i))) =
                 G b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:num->num` THEN DISCH_TAC
    THEN
  MP_TAC(ISPECL [`Tr:B ring`; `G:(num->num)->B`; `rr:num`] ML_IA_TB_MULT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:num->num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`Ri:C ring`; `Tr:B ring`; `h:C->B`; `{i:num | i < rr}`;
    `t:num->C`;
                 `b:num->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ra94_fr_carrier: iaavoid.ml, the local lemma. *)

let ML_IA_FR_CARRIER = prove
 (`!(r:R ring) M Sp (k:K ring) (alg:R->K) (thetabar:num+int->K).
     field k /\ ring_homomorphism (r,k) alg /\
     (!gn. gn IN cohcarrier_gens M Sp ==> thetabar gn IN ring_carrier k)
     ==> (!gn. gn IN cohcarrier_gens M Sp
              ==> cohcarrier_ml_at_frac r M Sp k alg thetabar
                    (poly_var r gn) IN
                  ring_carrier (cohcarrier_ml_at_ring r M Sp k alg thetabar))
                    /\
         (!c. c IN ring_carrier r
              ==> cohcarrier_ml_at_frac r M Sp k alg thetabar (poly_const r c)
                IN
                  ring_carrier (cohcarrier_ml_at_ring r M Sp k alg thetabar))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_ml_at_ring; cohcarrier_ml_at_frac] THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:R ring) (cohcarrier_gens M Sp))
     (ring_carrier(poly_ring r (cohcarrier_gens M Sp)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M Sp) (k:K ring) alg
        thetabar)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC
    RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:R ring) (cohcarrier_gens M Sp)` THEN
  ASM_REWRITE_TAC[POLY_VAR; POLY_CONST]);;

(* A module (Gm,e) over Ar whose operators op j are scalars; a ring          *)
(* homomorphism h of a ring Ri into the ring of operators generated by them  *)
(* makes Gm a module over Ri: a acts as any scalar P with the same operator  *)
(* (the local lemma ra83_gm_level of iaavoid.ml, for a homomorphism into the *)
(* ring of operators of the module itself and without surjectivity).         *)

let ML_IA_OP_MODULE = prove
 (`!(Ar:P ring) (Gm:B group) (e:P->B->B) (gens:J->bool) (op:J->B->B)
    (c:J->P) (Ri:C ring) (h:C->B->B).
        module Ar (Gm,e) /\
        (!j. j IN gens ==> c j IN ring_carrier Ar /\ op j = e (c j)) /\
        ring_homomorphism
          (Ri,cohcarrier_heckedata_op_subalgebra Ar (Gm,e) gens op) h
        ==> (!a. a IN ring_carrier Ri
                 ==> ?P. P IN ring_carrier Ar /\
                         RESTRICTION (group_carrier Gm) (e P) = h a) /\
            ?e'. module Ri (Gm,e') /\
                 !a P x. a IN ring_carrier Ri /\ P IN ring_carrier Ar /\
                         RESTRICTION (group_carrier Gm) (e P) = h a /\
                         x IN group_carrier Gm
                         ==> e' a x = e P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Ar:P ring`; `Gm:B group`; `e:P->B->B`; `gens:J->bool`;
                 `op:J->B->B`; `c:J->P`] ML_IAC_RA83_OP_SUB_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pop") (LABEL_TAC "img")) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Ri
        ==> ?P. P IN ring_carrier Ar /\
                RESTRICTION (group_carrier Gm) ((e:P->B->B) P) =
                (h:C->B->B) a`
  (LABEL_TAC "pre") THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:C->B->B) a IN
      IMAGE (\a. RESTRICTION (group_carrier Gm) ((e:P->B->B) a))
            (ring_carrier Ar)`
    MP_TAC THENL
     [USE_THEN "img" SUBST1_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Ri:C ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P P' x. P IN ring_carrier Ar /\ P' IN ring_carrier Ar /\
             RESTRICTION (group_carrier Gm) ((e:P->B->B) P) =
             RESTRICTION (group_carrier Gm) (e P') /\
             x IN group_carrier Gm
             ==> e P x = e P' x`
  (LABEL_TAC "cong") THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `sel = \a. @P. P IN ring_carrier Ar /\
                  RESTRICTION (group_carrier Gm) ((e:P->B->B) P) =
                  (h:C->B->B) a` THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Ri
        ==> (sel:C->P) a IN ring_carrier Ar /\
            RESTRICTION (group_carrier Gm) ((e:P->B->B) (sel a)) =
            (h:C->B->B) a`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN EXPAND_TAC "sel" THEN
    BETA_TAC THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "pre" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\(a:C) (x:B). (e:P->B->B) (sel a) x` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`Ar:P ring`;
      `cohcarrier_heckedata_op_subalgebra (Ar:P ring) (Gm,(e:P->B->B))
         (gens:J->bool) op`;
      `Ri:C ring`; `Gm:B group`; `e:P->B->B`;
      `\a. RESTRICTION (group_carrier Gm) ((e:P->B->B) a)`;
      `h:C->B->B`; `sel:C->P`] ML_IAC_RA83_MODULE_PULLBACK) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    ml_ia_conjs_tac [];
    REPEAT STRIP_TAC THEN BETA_TAC THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* THE MODULE OVER Ri ON A MODULE WITH DIAMONDS, in abstract form (the local *)
(* lemma ra99_rinf_de3 of iaavoid.ml without its part on power series).      *)
(* (Gm,e) is a module over Ar; the units d of a ring Zr act through scalars  *)
(* dx d, multiplicatively, and trivially for d in H; r acts through sc. A    *)
(* ring Ri maps by h into the ring of operators, with h (iota a) the         *)
(* operator of sc a and h (t i) the operator of the i-th generator           *)
(* gb (0,..,1,..,0) of a family gb of units that is multiplicative in the    *)
(* exponents; Gm has an r-basis of the dx (gb be) (v j), be in a box Eb of   *)
(* exponents, j < nn. Then Gm is a module over Ri in which the monomials in  *)
(* the t i act as the dx (gb be), with the same basis.                       *)

let ML_IA_RINF_ABS = prove
 (`!(r:R ring) (Ar:P ring) (Gm:B group) (e:P->B->B) (gens:J->bool)
    (op:J->B->B) (c:J->P) (sc:R->P) (Zr:D ring) (H:D->bool) (dx:D->P)
    (Ri:C ring) (h:C->B->B) (iota:R->C) (t:num->C) (gb:(num->num)->D)
    (Eb:(num->num)->bool) (v:num->B) rr nn p (ex:num->num).
        module Ar (Gm,e) /\
        (!j. j IN gens ==> c j IN ring_carrier Ar /\ op j = e (c j)) /\
        ring_homomorphism (r,Ar) sc /\
        H subgroup_of unit_group Zr /\
        (!d. ring_unit Zr d ==> dx d IN ring_carrier Ar) /\
        (!d d' y. ring_unit Zr d /\ ring_unit Zr d' /\ y IN group_carrier Gm
                  ==> e (dx d') (e (dx d) y) = e (dx (ring_mul Zr d d')) y) /\
        (!u y. u IN H /\ y IN group_carrier Gm ==> e (dx u) y = y) /\
        ring_homomorphism
          (Ri,cohcarrier_heckedata_op_subalgebra Ar (Gm,e) gens op) h /\
        ring_homomorphism (r,Ri) iota /\
        (!a. a IN ring_carrier r
             ==> h (iota a) = RESTRICTION (group_carrier Gm) (e (sc a))) /\
        (!i. i < rr
             ==> t i IN ring_carrier Ri /\
                 h (t i) =
                 RESTRICTION (group_carrier Gm)
                   (e (dx (gb (\j. if j = i then 1 else 0))))) /\
        (!bx. ring_unit Zr (gb bx)) /\
        gb (\i. 0) = ring_1 Zr /\
        (!bx x. x < rr
                ==> gb (\i. if i = x then bx i + 1 else bx i) =
                    ring_mul Zr (gb (\i. if i = x then 1 else 0)) (gb bx)) /\
        (!i. i < rr
             ==> ring_pow Zr (gb (\j. if j = i then 1 else 0)) (p EXP ex i)
                 IN H) /\
        (!be. be IN Eb ==> !i. ~(i < rr) ==> be i = 0) /\
        (!j. j < nn ==> v j IN group_carrier Gm) /\
        (!x. x IN group_carrier Gm
             ==> ?!cf. EXTENSIONAL (Eb CROSS {j | j < nn}) cf /\
                       (!z. z IN Eb CROSS {j | j < nn}
                            ==> cf z IN ring_carrier r) /\
                       x = group_sum Gm (Eb CROSS {j | j < nn})
                            (\z. e (sc (cf z))
                                   (e (dx (gb (FST z))) (v (SND z)))))
        ==> ?e'. module Ri (Gm,e') /\
                 module r (Gm,(\a x. e' (iota a) x)) /\
                 (!a. a IN ring_carrier Ri
                      ==> ?P. P IN ring_carrier Ar /\
                              RESTRICTION (group_carrier Gm) (e P) = h a) /\
                 (!a P x. a IN ring_carrier Ri /\ P IN ring_carrier Ar /\
                          RESTRICTION (group_carrier Gm) (e P) = h a /\
                          x IN group_carrier Gm
                          ==> e' a x = e P x) /\
                 (!x. x IN group_carrier Gm
                      ==> ?!cf. EXTENSIONAL (Eb CROSS {j | j < nn}) cf /\
                                (!z. z IN Eb CROSS {j | j < nn}
                                     ==> cf z IN ring_carrier r) /\
                                x = group_sum Gm (Eb CROSS {j | j < nn})
                                     (\z. e' (iota (cf z))
                                           (e' (ring_product Ri {i | i < rr}
                                                 (\i. ring_pow Ri (t i)
                                                        (FST z i)))
                                               (v (SND z))))) /\
                 (!i x. i < rr /\ x IN group_carrier Gm
                        ==> e' (ring_pow Ri (t i) (p EXP ex i)) x = x) /\
                 (!be y. be IN Eb /\ y IN group_carrier Gm
                         ==> e' (ring_product Ri {i | i < rr}
                                   (\i. ring_pow Ri (t i) (be i))) y =
                             e (dx (gb be)) y) /\
                 (!a y. a IN ring_carrier r /\ y IN group_carrier Gm
                        ==> e' (iota a) y = e (sc a) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["mod"; "ops"; "sc"; "hsub"; "dxc"; "dxm"; "dxh"; "h"; "iota"; "hio";
    "t"; "gbu"; "gb0"; "gbs"; "gbp"; "box"; "v"; "bas"]) THEN
  SUBGOAL_THEN `ring_1 Zr IN (H:D->bool)` (LABEL_TAC "h1") THENL
   [USE_THEN "hsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ar:P ring`; `Gm:B group`; `e:P->B->B`; `gens:J->bool`;
                 `op:J->B->B`; `c:J->P`; `Ri:C ring`; `h:C->B->B`]
     ML_IA_OP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pre")
   (X_CHOOSE_THEN `e':C->B->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "emod") (LABEL_TAC "eact")))) THEN
  MP_TAC(ISPECL [`Ar:P ring`; `Gm:B group`; `e:P->B->B`; `gens:J->bool`;
                 `op:J->B->B`; `c:J->P`; `unit_group (Zr:D ring)`;
                 `H:D->bool`; `dx:D->P`] ML_IA_OP_DIAM) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP] THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(ml_ia_label_conjuncts ["dmc"; "dmh"; "dmm"; "dmu"]) THEN
  MP_TAC(ISPECL [`Ri:C ring`; `t:num->C`; `rr:num`] ML_IAC_RA93_TB) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "t" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts ["tbc"; "tb0"; "tbs"]) THEN
  MP_TAC(ISPECL
   [`Ri:C ring`;
    `cohcarrier_heckedata_op_subalgebra (Ar:P ring) (Gm,(e:P->B->B))
       (gens:J->bool) op`;
    `h:C->B->B`; `t:num->C`; `rr:num`;
    `\bx:num->num. RESTRICTION (group_carrier Gm)
                     ((e:P->B->B) (dx ((gb:(num->num)->D) bx)))`]
    ML_IA_TB_DIAM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ml_ia_conjs_tac
     [X_GEN_TAC `bx:num->num` THEN USE_THEN "dmc" MATCH_MP_TAC THEN
      USE_THEN "gbu" MATCH_ACCEPT_TAC;
      USE_THEN "gb0" SUBST1_TAC THEN USE_THEN "dmh" MATCH_MP_TAC THEN
      USE_THEN "h1" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`bx:num->num`; `x:num`] THEN DISCH_TAC THEN
      USE_THEN "gbs" (MP_TAC o SPECL [`bx:num->num`; `x:num`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "dmm" MATCH_MP_TAC THEN
      CONJ_TAC THEN USE_THEN "gbu" MATCH_ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "htb")] THEN
  SUBGOAL_THEN
   `!be y. be IN Eb /\ y IN group_carrier Gm
           ==> (e':C->B->B)
                 (ring_product Ri {i | i < rr}
                    (\i. ring_pow Ri ((t:num->C) i) (be i))) y =
               (e:P->B->B) (dx ((gb:(num->num)->D) be)) y`
  (LABEL_TAC "etb") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "eact" MATCH_MP_TAC THEN
    ml_ia_conjs_tac
     [USE_THEN "dxc" MATCH_MP_TAC THEN USE_THEN "gbu" MATCH_ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN USE_THEN "htb" MATCH_MP_TAC THEN
      USE_THEN "box" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier r /\ y IN group_carrier Gm
          ==> (e':C->B->B) ((iota:R->C) a) y = (e:P->B->B) (sc a) y`
  (LABEL_TAC "eio") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "eact" MATCH_MP_TAC THEN
    ml_ia_conjs_tac
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "hio" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (Gm:B group,(\a x. (e':C->B->B) ((iota:R->C) a) x))`
  (LABEL_TAC "erm") THENL
   [MP_TAC(ISPECL [`Ri:C ring`; `Ri:C ring`; `r:R ring`; `Gm:B group`;
                   `e':C->B->B`; `I:C->C`; `iota:R->C`; `iota:R->C`]
       ML_IAC_RA83_MODULE_PULLBACK) THEN
    REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(MESON_TAC[] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cf. (!z. z IN Eb CROSS {j:num | j < nn}
              ==> (cf:(num->num)#num->R) z IN ring_carrier r)
         ==> group_sum Gm (Eb CROSS {j | j < nn})
              (\z. (e':C->B->B) ((iota:R->C) (cf z))
                     (e' (ring_product Ri {i | i < rr}
                            (\i. ring_pow Ri ((t:num->C) i) (FST z i)))
                         ((v:num->B) (SND z)))) =
             group_sum Gm (Eb CROSS {j | j < nn})
              (\z. (e:P->B->B) (sc (cf z))
                     (e (dx ((gb:(num->num)->D) (FST z))) (v (SND z))))`
  (LABEL_TAC "sums") THENL
   [X_GEN_TAC `cf:(num->num)#num->R` THEN DISCH_THEN(LABEL_TAC "cf") THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`be:num->num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "cf" (MP_TAC o SPEC `(be:num->num),(j:num)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM]; DISCH_TAC] THEN
    SUBGOAL_THEN `(v:num->B) j IN group_carrier Gm` ASSUME_TAC THENL
     [USE_THEN "v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "etb" (MP_TAC o SPECL [`be:num->num`; `(v:num->B) j`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eio" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dxc" MATCH_MP_TAC THEN
    USE_THEN "gbu" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < rr /\ x IN group_carrier Gm
          ==> (e':C->B->B) (ring_pow Ri ((t:num->C) i) (p EXP ex i)) x = x`
  (LABEL_TAC "epow") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "t" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`Ri:C ring`;
      `cohcarrier_heckedata_op_subalgebra (Ar:P ring) (Gm,(e:P->B->B))
         (gens:J->bool) op`;
      `h:C->B->B`; `Gm:B group`; `e':C->B->B`; `Ar:P ring`; `e:P->B->B`;
      `\a. RESTRICTION (group_carrier Gm) ((e:P->B->B) a)`;
      `Zr:D ring`;
      `\d. RESTRICTION (group_carrier Gm) ((e:P->B->B) ((dx:D->P) d))`;
      `H:D->bool`; `ring_pow Ri ((t:num->C) i) (p EXP ex i)`;
      `(gb:(num->num)->D) (\j. if j = i then 1 else 0)`;
      `p EXP (ex:num->num) i`] ML_IAC_RA96_EPRIME_TRIV) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ml_ia_conjs_tac
       [MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL
         [`Ri:C ring`;
          `cohcarrier_heckedata_op_subalgebra (Ar:P ring) (Gm,(e:P->B->B))
             (gens:J->bool) op`;
          `h:C->B->B`] RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`(t:num->C) i`; `p EXP (ex:num->num) i`])
        THEN ASM_REWRITE_TAC[];
        USE_THEN "gbp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `e':C->B->B` THEN
  ml_ia_conjs_tac
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "bas" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ML_IA_EXISTS_UNIQUE_CONG THEN
    USE_THEN "sums" ACCEPT_TAC]);;

(* The map hs from the power series ring in rr variables (the local lemma    *)
(* ra94_hs_data of iaavoid.ml) WITHOUT surjectivity of h: it is enough that  *)
(* each dg i and an inverse of it have preimages under h. The lemma is       *)
(* applied to the image of h, a subring of Tr.                               *)

let ML_IA_HS_DATA = prove
 (`!(r:R ring) (sv:W->bool) (Ri:C ring) (Tr:B ring) (cs:((W->num)->R)->C)
    (h:C->B) (rr:num) (dg:num->B).
        local_ring r /\ FINITE sv /\
        ring_homomorphism(powser_ring r sv,Ri) cs /\
        IMAGE cs (ring_carrier(powser_ring r sv)) = ring_carrier Ri /\
        ring_homomorphism(Ri,Tr) h /\
        (!i. i < rr
             ==> ?a a'. a IN ring_carrier Ri /\ a' IN ring_carrier Ri /\
                        h a = dg i /\
                        ring_mul Tr (h a) (h a') = ring_1 Tr)
        ==> ?hs t w.
              ring_homomorphism(powser_ring r {i:num | i < rr},Ri) hs /\
              (!c. c IN ring_carrier r
                   ==> hs (poly_const r c) = cs (poly_const r c)) /\
              (!q. q IN ring_carrier(powser_ring r {i:num | i < rr})
                   ==> ?q'. q' IN ring_carrier(powser_ring r sv) /\
                            hs q = cs q' /\
                            q' monomial_1 = q monomial_1) /\
              (!i. i < rr
                   ==> ring_unit r (w i) /\ t i IN ring_carrier Ri /\
                       h (t i) = dg i /\
                       hs (poly_var r i) =
                       ring_sub Ri (ring_mul Ri (hs (poly_const r (w i)))
                                                (t i))
                                   (ring_1 Ri))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `sv:W->bool`; `Ri:C ring`;
    `subring_generated (Tr:B ring) (IMAGE (h:C->B) (ring_carrier Ri))`;
    `cs:((W->num)->R)->C`; `h:C->B`; `rr:num`; `dg:num->B`]
   ML_IAC_RA94_HS_DATA) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:C->B) (ring_carrier Ri) subring_of Tr`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `Ri:C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `a':C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC))))) THEN
  REWRITE_TAC[ring_unit] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `(h:C->B) a'` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC);;

(* The D-clause (the local lemma ra83_dclause of iaavoid.ml, with a factor): *)
(* if h Dc is u times the operator of P, u the operator of Pu, and P maps    *)
(* the module into P0 times itself, then Dc maps it into gl times itself, gl *)
(* a preimage of the operator of P0.                                         *)

let ML_IA_DCLAUSE = prove
 (`!(Ar:P ring) (Ri:C ring) (Tr:U ring) (Gm:B group) (e0:P->B->B)
    (e':C->B->B) (pop:P->U) (h:C->U) Dc gl P Pu P0.
        module Ar (Gm,e0) /\ ring_homomorphism (Ar,Tr) pop /\
        (!a Pa x. a IN ring_carrier Ri /\ Pa IN ring_carrier Ar /\
                  pop Pa = h a /\ x IN group_carrier Gm
                  ==> e' a x = e0 Pa x) /\
        Dc IN ring_carrier Ri /\ gl IN ring_carrier Ri /\
        P IN ring_carrier Ar /\ Pu IN ring_carrier Ar /\
        P0 IN ring_carrier Ar /\
        h Dc = ring_mul Tr (pop Pu) (pop P) /\ h gl = pop P0 /\
        (!x. x IN group_carrier Gm
             ==> ?y. y IN group_carrier Gm /\ e0 P x = e0 P0 y)
        ==> !x. x IN group_carrier Gm
                ==> ?y. y IN group_carrier Gm /\ e' Dc x = e' gl y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["mod"; "pop"; "eact"; "Dc"; "gl"; "P"; "Pu"; "P0"; "hD"; "hg"; "lam"])
  THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "lam" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Ar:P ring`; `Gm:B group`; `e0:P->B->B`] MODULE_MUL_SMUL)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mm") THEN
  EXISTS_TAC `(e0:P->B->B) Pu y` THEN
  SUBGOAL_THEN `(e0:P->B->B) Pu y IN group_carrier Gm` ASSUME_TAC THENL
   [USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(e0:P->B->B) (ring_mul Ar Pu P) x` THEN CONJ_TAC THENL
   [USE_THEN "eact" MATCH_MP_TAC THEN
    USE_THEN "pop" (fun th ->
      ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(e0:P->B->B) P0 (e0 Pu y)` THEN CONJ_TAC THENL
   [USE_THEN "mm" (MP_TAC o SPECL [`Pu:P`; `P:P`; `x:B`]) THEN
    USE_THEN "mm" (MP_TAC o SPECL [`Pu:P`; `P0:P`; `y:B`]) THEN
    USE_THEN "mm" (MP_TAC o SPECL [`P0:P`; `Pu:P`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `ring_mul Ar (P0:P) Pu = ring_mul Ar Pu P0` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "eact" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE HECKE SIDE.                                                           *)
(* ========================================================================= *)

(* The character psi on the diamonds at Tp of a level L: a map on the        *)
(* integers that factors through the residues modulo the product of Tp, is   *)
(* multiplicative on the integers prime to it, of p-power order there and    *)
(* congruent to 1 modulo lam, is a character of the diamonds at Tp that is   *)
(* trivial on the classes of order prime to p (the conditions of the         *)
(* psi-quotient).                                                            *)

let ML_IA_PSI_DIAMONDS = prove
 (`!(r:R ring) p L (Tp:num->bool) (Wq:num->bool) (psi:int->R) (lam:R).
        FINITE Tp /\ (!v. v IN Tp ==> prime v) /\
        nproduct Tp I divides L /\ Tp SUBSET Wq /\
        (!d. psi d IN ring_carrier r) /\
        (!d d'. (d == d') (mod &(nproduct Tp I)) ==> psi d = psi d') /\
        (!d d'. coprime(d,&(nproduct Tp I)) /\ coprime(d',&(nproduct Tp I))
                ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
        psi (&1) = ring_1 r /\
        (?e. !d. coprime(d,&(nproduct Tp I))
                 ==> ring_pow r (psi d) (p EXP e) = ring_1 r) /\
        (!d. coprime(d,&(nproduct Tp I))
             ==> ring_divides r lam (ring_sub r (psi d) (ring_1 r)))
        ==> cohcarrier_tw_diamonds_at L Tp SUBSET
            group_carrier(unit_group(integer_mod_ring L)) /\
            ring_1 (integer_mod_ring L) IN cohcarrier_tw_diamonds_at L Tp /\
            (!d d'. d IN cohcarrier_tw_diamonds_at L Tp /\
                    d' IN cohcarrier_tw_diamonds_at L Tp
                    ==> ring_mul (integer_mod_ring L) d d' IN
                        cohcarrier_tw_diamonds_at L Tp /\
                        psi (ring_mul (integer_mod_ring L) d d') =
                        ring_mul r (psi d) (psi d')) /\
            (!d. d IN cohcarrier_tw_diamonds_at L Tp
                 ==> psi d IN ring_carrier r) /\
            psi (ring_1 (integer_mod_ring L)) = ring_1 r /\
            (!d. d IN cohcarrier_tw_diamonds_at L Tp /\
                 d IN cohcarrier_tw_units p L Wq
                 ==> psi d = ring_1 r) /\
            (!d. d IN cohcarrier_tw_diamonds_at L Tp
                 ==> psi d IN ring_carrier r /\
                     ring_divides r lam (ring_sub r (psi d) (ring_1 r)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["fin"; "pr"; "div"; "sub"; "p1"; "p2"; "p3"; "p4"; "p5"; "p6"]) THEN
  USE_THEN "div" (LABEL_TAC "mL" o REWRITE_RULE[num_divides]) THEN
  SUBGOAL_THEN
   `!x y:int. (x == y) (mod &L) ==> (psi:int->R) x = psi y`
  (LABEL_TAC "p2L") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "p2" MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:int == y) (mod &L)` THEN USE_THEN "mL" MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN cohcarrier_tw_diamonds_at L Tp
        ==> coprime(d,&(nproduct (Tp:num->bool) I))`
  (LABEL_TAC "dc") THENL
   [REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM; UNIT_GROUP;
                INTEGER_MOD_RING_UNIT] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `coprime(d:int,&L)` THEN
    USE_THEN "mL" MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `Tp:num->bool`] COHCARRIER_TW_DIAMONDS_AT_SUBGROUP)
  THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_diamonds_at; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    USE_THEN "sg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[UNIT_GROUP];
    MAP_EVERY X_GEN_TAC [`d:int`; `d':int`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`;
                     `cohcarrier_tw_diamonds_at L Tp`; `d:int`; `d':int`]
        IN_SUBGROUP_MUL) THEN
      ASM_REWRITE_TAC[UNIT_GROUP];
      REWRITE_TAC[INTEGER_MOD_RING] THEN
      TRANS_TAC EQ_TRANS `(psi:int->R) (d * d')` THEN CONJ_TAC THENL
       [USE_THEN "p2L" MATCH_MP_TAC THEN
        REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
        USE_THEN "p3" MATCH_MP_TAC THEN CONJ_TAC THEN
        USE_THEN "dc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    REPEAT STRIP_TAC THEN USE_THEN "p1" MATCH_ACCEPT_TAC;
    REWRITE_TAC[INTEGER_MOD_RING] THEN USE_THEN "p4" (SUBST1_TAC o SYM) THEN
    USE_THEN "p2L" MATCH_MP_TAC THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
    X_GEN_TAC `d:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d:int,&(nproduct (Tp:num->bool) I))` ASSUME_TAC
    THENL
     [USE_THEN "dc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `d:int`; `Tp:num->bool`]
       ML_IA_POW_CONG_NPRODUCT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "pr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(d:int) IN cohcarrier_tw_units p L Wq` THEN
      REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num` o CONJUNCT2) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(v:num) IN Tp` THEN USE_THEN "sub" MP_TAC THEN
        SET_TAC[];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "p5" (X_CHOOSE_THEN `e:num` (MP_TAC o SPEC `d:int`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ML_IA_RING_POW_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`c:num`; `p EXP e`] THEN
    ASM_REWRITE_TAC[COPRIME_REXP] THEN
    MP_TAC(ISPECL [`r:R ring`; `psi:int->R`;
                   `&(nproduct (Tp:num->bool) I):int`] ML_IA_PSI_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:int`; `c:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "p4" (SUBST1_TAC o SYM) THEN USE_THEN "p2" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "p1" MATCH_ACCEPT_TAC;
      USE_THEN "p6" MATCH_MP_TAC THEN USE_THEN "dc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* The character quotient MP of the Taylor-Wiles module ML by the span nspn  *)
(* of the <d>x - psi(d)x, d in D (any D, any psi): the module facts.         *)

let ML_IA_CHARQ = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R).
        ~(cohcarrier_tw_level N Q = 0) /\
        (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
             ==> th x IN ring_carrier k)
        ==> let Ar = cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) Sp k
                       alg th
            and ML = cohcarrier_tw_ml r p N Tp Q Sp k alg th
            and MP = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi
            and nspn = cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi in
            module Ar ML /\ submodule Ar ML nspn /\
            module Ar MP /\
            abelian_group (FST MP) /\
            (!y. y IN group_carrier(FST ML)
                 ==> right_coset (FST ML) nspn y IN group_carrier(FST MP)) /\
            (!x. x IN group_carrier(FST MP)
                 ==> ?y. y IN group_carrier(FST ML) /\
                         x = right_coset (FST ML) nspn y) /\
            (!a y. a IN ring_carrier Ar /\ y IN group_carrier(FST ML)
                   ==> SND MP a (right_coset (FST ML) nspn y) =
                       right_coset (FST ML) nspn (SND ML a y)) /\
            (!a a' x. (!y. y IN group_carrier(FST ML)
                           ==> SND ML a y = SND ML a' y) /\
                      x IN group_carrier(FST MP)
                      ==> SND MP a x = SND MP a' x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `module (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
              (k:K ring) alg th)
           (cohcarrier_tw_ml r p N Tp Q Sp k alg th)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_ml; cohcarrier_ml_at_ring] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_ML_AT_GENS THEN
    ASM_SIMP_TAC[COHCARRIER_TW_UNITS_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
                 (k:K ring) alg th)
              (cohcarrier_tw_ml r p N Tp Q Sp k alg th)
              (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_char_span] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_tw_char_quotient] THEN
  MATCH_MP_TAC ML_IA_QUOTIENT_MODULE_FACTS THEN ASM_REWRITE_TAC[]);;

(* The diamonds on the character quotient MP and in its Hecke ring TP (the   *)
(* local lemmas ra99_m0_dm and ra94_ml_diam_tt of iaavoid.ml for any D and   *)
(* psi): they act multiplicatively, trivially for the units of H_Q; the      *)
(* operators of the localized polynomial ring Ar form TP; the operators of   *)
(* the diamonds lie in TP, multiply there, and those of the diamonds at Q    *)
(* have inverses among themselves.                                           *)

let ML_IA_CHARQ_DIAM = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R).
        ~(cohcarrier_tw_level N Q = 0) /\
        (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
             ==> th x IN ring_carrier k)
        ==> let Ar = cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) Sp k
                       alg th
            and MP = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi
            and TP = cohcarrier_tw_char_hecke_ring r p N Tp Q Sp k alg th D
                       psi
            and frc = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k
                       alg th
            and Zr = integer_mod_ring (cohcarrier_tw_level N Q)
            and H = cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                      (Tp UNION Q) in
            (!d. ring_unit Zr d
                 ==> frc (poly_var r (INR d)) IN ring_carrier Ar) /\
            (!d d' y. ring_unit Zr d /\ ring_unit Zr d' /\
                      y IN group_carrier(FST MP)
                      ==> SND MP (frc (poly_var r (INR d')))
                            (SND MP (frc (poly_var r (INR d))) y) =
                          SND MP (frc (poly_var r (INR (ring_mul Zr d d'))))
                            y) /\
            (!u y. u IN H /\ y IN group_carrier(FST MP)
                   ==> SND MP (frc (poly_var r (INR u))) y = y) /\
            ring_homomorphism (Ar,TP)
              (\a. RESTRICTION (group_carrier(FST MP)) (SND MP a)) /\
            IMAGE (\a. RESTRICTION (group_carrier(FST MP)) (SND MP a))
                  (ring_carrier Ar) = ring_carrier TP /\
            (!d. ring_unit Zr d
                 ==> RESTRICTION (group_carrier(FST MP))
                       (SND MP (frc (poly_var r (INR d)))) IN
                     ring_carrier TP) /\
            (!u. u IN H
                 ==> RESTRICTION (group_carrier(FST MP))
                       (SND MP (frc (poly_var r (INR u)))) = ring_1 TP) /\
            (!d d'. ring_unit Zr d /\ ring_unit Zr d'
                    ==> ring_mul TP
                          (RESTRICTION (group_carrier(FST MP))
                             (SND MP (frc (poly_var r (INR d)))))
                          (RESTRICTION (group_carrier(FST MP))
                             (SND MP (frc (poly_var r (INR d'))))) =
                        RESTRICTION (group_carrier(FST MP))
                          (SND MP (frc (poly_var r
                                        (INR (ring_mul Zr d d')))))) /\
            (!d. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q
                 ==> ?d'. d' IN cohcarrier_tw_diamonds_at
                                  (cohcarrier_tw_level N Q) Q /\
                          ring_mul TP
                            (RESTRICTION (group_carrier(FST MP))
                               (SND MP (frc (poly_var r (INR d)))))
                            (RESTRICTION (group_carrier(FST MP))
                               (SND MP (frc (poly_var r (INR d'))))) =
                          ring_1 TP)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
                 `D:int->bool`; `psi:int->R`] ML_IA_CHARQ) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["modL"; "sub"; "modP"; "ab"; "qc"; "qs"; "qa"; "qg"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`; `th:num+int->K`]
     ML_IA_FR_CARRIER) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frg") (LABEL_TAC "frc")) THEN
  SUBGOAL_THEN
   `!d. ring_unit (integer_mod_ring (cohcarrier_tw_level N Q)) d
        ==> cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
              (k:K ring) alg th (poly_var r (INR d)) IN
            ring_carrier(cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q)
                           Sp k alg th)`
  (LABEL_TAC "frd") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN USE_THEN "frg" MATCH_MP_TAC THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q) subgroup_of
    unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`
  (LABEL_TAC "hsub") THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) IN
    cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`
  (LABEL_TAC "h1") THENL
   [USE_THEN "hsub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
        ==> ring_unit (integer_mod_ring(cohcarrier_tw_level N Q)) u`
  (LABEL_TAC "hu") THENL
   [REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM; UNIT_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d d' y.
        ring_unit (integer_mod_ring(cohcarrier_tw_level N Q)) d /\
        ring_unit (integer_mod_ring(cohcarrier_tw_level N Q)) d' /\
        y IN group_carrier(FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp
                                 (k:K ring) alg th))
        ==> SND(cohcarrier_tw_ml r p N Tp Q Sp k alg th)
              (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
                 (poly_var r (INR d')))
              (SND(cohcarrier_tw_ml r p N Tp Q Sp k alg th)
                 (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg
                    th (poly_var r (INR d))) y) =
            SND(cohcarrier_tw_ml r p N Tp Q Sp k alg th)
              (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
                 (poly_var r (INR (ring_mul
                    (integer_mod_ring(cohcarrier_tw_level N Q)) d d')))) y`
  (LABEL_TAC "mlm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `cohcarrier_tw_level N Q`;
      `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
      `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `d:int`;
      `d':int`; `y:mlia_ml`] ML_IAC_RA79_ML_DIAM_MUL) THEN
    REWRITE_TAC[GSYM cohcarrier_tw_ml] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u y.
        u IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q) /\
        y IN group_carrier(FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp
                                 (k:K ring) alg th))
        ==> SND(cohcarrier_tw_ml r p N Tp Q Sp k alg th)
              (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
                 (poly_var r (INR u))) y = y`
  (LABEL_TAC "mlh") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `cohcarrier_tw_level N Q`;
      `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
      `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `u:int`;
      `y:mlia_ml`] ML_IAC_RA79_ML_DIAM_TRIV) THEN
    REWRITE_TAC[GSYM cohcarrier_tw_ml] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th`;
    `cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th`;
    `cohcarrier_tw_char_span (r:R ring) p N Tp Q Sp (k:K ring) alg th D psi`;
    `integer_mod_ring (cohcarrier_tw_level N Q)`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `\d. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r (INR d))`]
   ML_IA_QUOTIENT_DIAM) THEN
  BETA_TAC THEN REWRITE_TAC[GSYM cohcarrier_tw_char_quotient] THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mpm") (LABEL_TAC "mph")) THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th`;
    `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `cohcarrier_gens (cohcarrier_tw_level N Q) Sp`;
    `\x. SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring)
               alg th D psi)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
               (poly_var r x))`;
    `\x. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r x)`]
   ML_IAC_RA83_OP_SUB_PHI) THEN
  REWRITE_TAC[PAIR] THEN BETA_TAC THEN
  REWRITE_TAC[GSYM cohcarrier_tw_char_hecke_ring] THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pop") (LABEL_TAC "img")) THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th`;
    `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `cohcarrier_gens (cohcarrier_tw_level N Q) Sp`;
    `\x. SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring)
               alg th D psi)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
               (poly_var r x))`;
    `\x. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r x)`;
    `unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `\d. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r (INR d))`]
   ML_IA_OP_DIAM) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP] THEN
  BETA_TAC THEN REWRITE_TAC[GSYM cohcarrier_tw_char_hecke_ring] THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(ml_ia_label_conjuncts ["tpc"; "tph"; "tpm"; "tpu"]) THEN
  ml_ia_conjs_tac
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`cohcarrier_tw_level N Q`; `Q:num->bool`]
       COHCARRIER_TW_DIAMONDS_AT_SUBGROUP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cohcarrier_tw_level] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET th) THEN
      MP_TAC(SPEC `d:int`
       (MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_INV) th))) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `d:int`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    EXISTS_TAC `ring_inv (integer_mod_ring (cohcarrier_tw_level N Q)) d` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_unit (integer_mod_ring (cohcarrier_tw_level N Q))
        (ring_inv (integer_mod_ring (cohcarrier_tw_level N Q)) d) /\
      ring_mul (integer_mod_ring (cohcarrier_tw_level N Q)) d
        (ring_inv (integer_mod_ring (cohcarrier_tw_level N Q)) d) =
      ring_1 (integer_mod_ring (cohcarrier_tw_level N Q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV]; ALL_TAC] THEN
    USE_THEN "tpm" (MP_TAC o SPECL
     [`d:int`; `ring_inv (integer_mod_ring (cohcarrier_tw_level N Q)) d`])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tph" MATCH_MP_TAC THEN
    USE_THEN "h1" ACCEPT_TAC]);;

(* THE BASIS OF THE CHARACTER QUOTIENT in the form that the patching uses    *)
(* (the local lemma ra99_qb4d3 of iaavoid.ml, for a character psi of D): the *)
(* classes of the <gb be> y_j, be in the box Eb, j < nn, y_j an enumeration  *)
(* of the basis b of ML over the group ring. The classes cl0 of the units    *)
(* modulo H_Q D, their representatives rep0 in D0 and the family gb with     *)
(* gb be / rep0 be in H_Q are given (they come from ML_IAC_RA99_CLASSES3     *)
(* and do not depend on psi). From ML_PSI_QUOTIENT_BASIS: <gb be> and        *)
(* <rep0 be> are the same operator.                                          *)

let ML_IA_QB = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R) (D0:int->bool)
    (b:mlia_ml->bool) (Eb:(num->num)->bool) (cl0:int->num->num)
    (rep0:(num->num)->int) (gb:(num->num)->int) (yy:num->mlia_ml) nn.
        ~(cohcarrier_tw_level N Q = 0) /\
        (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
             ==> th x IN ring_carrier k) /\
        cohcarrier_tw_free_basis r p N Tp Q Sp k alg th D0 b /\
        D SUBSET
        group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
        ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) IN D /\
        (!d d'. d IN D /\ d' IN D
                ==> ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) d d'
                    IN D /\
                    psi (ring_mul (integer_mod_ring(cohcarrier_tw_level N Q))
                           d d') =
                    ring_mul r (psi d) (psi d')) /\
        (!d. d IN D ==> psi d IN ring_carrier r) /\
        psi (ring_1 (integer_mod_ring(cohcarrier_tw_level N Q))) = ring_1 r /\
        (!d. d IN D /\
             d IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
             ==> psi d = ring_1 r) /\
        FINITE Eb /\
        (!u. u IN group_carrier
                   (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
             ==> cl0 u IN Eb) /\
        (!u u'. u IN group_carrier
                     (unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
                u' IN group_carrier
                       (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                ==> (cl0 u = cl0 u' <=>
                     ?hh dv. hh IN cohcarrier_tw_units p
                                     (cohcarrier_tw_level N Q) (Tp UNION Q) /\
                             dv IN D /\
                             u = ring_mul
                                   (integer_mod_ring(cohcarrier_tw_level N Q))
                                   hh
                                   (ring_mul
                                     (integer_mod_ring
                                        (cohcarrier_tw_level N Q)) dv u'))) /\
        (!be. be IN Eb ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) /\
        (!bx. gb bx IN group_carrier
                        (unit_group(integer_mod_ring
                                      (cohcarrier_tw_level N Q)))) /\
        (!be. be IN Eb
              ==> group_mul
                    (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                    (gb be)
                    (group_inv
                      (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                      (rep0 be)) IN
                  cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                    (Tp UNION Q)) /\
        (!j. j < nn ==> yy j IN b) /\
        (!y. y IN b ==> ?!j. j < nn /\ yy j = y)
        ==> let ML = cohcarrier_tw_ml r p N Tp Q Sp k alg th
            and MP = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi
            and nspn = cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi
            and frc = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k
                       alg th in
            !x. x IN group_carrier(FST MP)
                ==> ?!cf. EXTENSIONAL (Eb CROSS {j | j < nn}) cf /\
                          (!z. z IN Eb CROSS {j | j < nn}
                               ==> cf z IN ring_carrier r) /\
                          x = group_sum (FST MP) (Eb CROSS {j | j < nn})
                               (\z. SND MP (frc (poly_const r (cf z)))
                                     (SND MP
                                       (frc (poly_var r (INR (gb (FST z)))))
                                       (right_coset (FST ML) nspn
                                          (yy (SND z)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["l0"; "ldiv"; "fk"; "alg"; "thc"; "fb"; "dsub"; "d1"; "dmul"; "psc";
    "ps1"; "psh"; "fe"; "cle"; "cli"; "rep"; "gbu"; "gbr"; "y1"; "y2"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
                 `D:int->bool`; `psi:int->R`] ML_IA_CHARQ) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["modL"; "sub"; "modP"; "ab"; "qc"; "qs"; "qa"; "qg"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
                 `D:int->bool`; `psi:int->R`] ML_IA_CHARQ_DIAM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["frd"; "mpm"; "mph"; "pop"; "img"; "tpc"; "tph"; "tpm"; "tpi"]) THEN
  USE_THEN "fb" (MP_TAC o GEN_REWRITE_RULE I [cohcarrier_tw_free_basis]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["fd0"; "fbf"; "d0s"; "d0u"; "bsub"; "bun"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `D:int->bool`;
    `psi:int->R`; `D0:int->bool`; `b:mlia_ml->bool`; `Eb:(num->num)->bool`;
    `cl0:int->num->num`; `rep0:(num->num)->int`] ML_PSI_QUOTIENT_BASIS) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; DISCH_THEN(LABEL_TAC "bas0")] THEN
  X_GEN_TAC `x:mlia_mp` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `\(a:R) (w:mlia_mp).
        SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring)
              alg th D psi)
           (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
              (poly_const r a)) w`;
    `Eb:(num->num)->bool`; `b:mlia_ml->bool`; `yy:num->mlia_ml`; `nn:num`;
    `\z:(num->num)#mlia_ml.
        right_coset (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring)
                           alg th))
          (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)
          (SND(cohcarrier_tw_ml r p N Tp Q Sp k alg th)
             (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
                (poly_var r (INR ((rep0:(num->num)->int) (FST z)))))
             (SND z))`;
    `x:mlia_mp`] ML_IAC_RA92_REINDEX) THEN
  BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [USE_THEN "bas0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ML_IA_EXISTS_UNIQUE_CONG THEN
  X_GEN_TAC `cf:(num->num)#num->R` THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
  BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`be:num->num`; `j:num`] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(yy:num->mlia_ml) j IN
    group_carrier(FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg
                        th))`
  ASSUME_TAC THENL
   [USE_THEN "bsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "y1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring(cohcarrier_tw_level N Q))
      ((gb:(num->num)->int) be) /\
    ring_unit (integer_mod_ring(cohcarrier_tw_level N Q))
      ((rep0:(num->num)->int) be) /\
    ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) (gb be)
      (ring_inv (integer_mod_ring(cohcarrier_tw_level N Q)) (rep0 be)) IN
    cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "gbu" (MP_TAC o SPEC `be:num->num`) THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      USE_THEN "d0s" (MP_TAC o SPEC `(rep0:(num->num)->int) be` o
                      REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `be:num->num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "gbr" (MP_TAC o SPEC `be:num->num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[UNIT_GROUP]]];
    ALL_TAC] THEN
  USE_THEN "qa" (MP_TAC o SPECL
   [`cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th (poly_var r (INR ((rep0:(num->num)->int) be)))`;
    `(yy:num->mlia_ml) j`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "frd" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th`;
    `cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg th
       D psi`;
    `integer_mod_ring (cohcarrier_tw_level N Q)`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `\d. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r (INR d))`;
    `(gb:(num->num)->int) be`; `(rep0:(num->num)->int) be`;
    `right_coset (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring)
                        alg th))
       (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)
       ((yy:num->mlia_ml) j)`] ML_IA_DIAM_CLASS) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ml_ia_conjs_tac
   [USE_THEN "qc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* THE MODULE OVER Ri ON THE CHARACTER QUOTIENT (the local lemma             *)
(* ra99_rinf_de3 of iaavoid.ml for a character psi of D, a homomorphism h    *)
(* into the Hecke ring of the quotient, no surjectivity, the elements t i    *)
(* given): the instance of ML_IA_RINF_ABS at the quotient with the basis     *)
(* of ML_IA_QB.                                                              *)
(* Used twice by the head: at psi with Ri the slices ring, and at the        *)
(* trivial character with Ri the localized polynomial ring (for the rank).   *)

let ML_IA_RINF = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R) (D0:int->bool)
    (b:mlia_ml->bool) (Eb:(num->num)->bool) (cl0:int->num->num)
    (rep0:(num->num)->int) (gb:(num->num)->int) (yy:num->mlia_ml) nn rr
    (ex:num->num) (Ri:C ring) (h:C->mlia_mp->mlia_mp) (iota:R->C)
    (t:num->C).
        ~(cohcarrier_tw_level N Q = 0) /\
        (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
             ==> th x IN ring_carrier k) /\
        cohcarrier_tw_free_basis r p N Tp Q Sp k alg th D0 b /\
        D SUBSET
        group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
        ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) IN D /\
        (!d d'. d IN D /\ d' IN D
                ==> ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) d d'
                    IN D /\
                    psi (ring_mul (integer_mod_ring(cohcarrier_tw_level N Q))
                           d d') =
                    ring_mul r (psi d) (psi d')) /\
        (!d. d IN D ==> psi d IN ring_carrier r) /\
        psi (ring_1 (integer_mod_ring(cohcarrier_tw_level N Q))) = ring_1 r /\
        (!d. d IN D /\
             d IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
             ==> psi d = ring_1 r) /\
        FINITE Eb /\
        (!u. u IN group_carrier
                   (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
             ==> cl0 u IN Eb) /\
        (!u u'. u IN group_carrier
                     (unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
                u' IN group_carrier
                       (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                ==> (cl0 u = cl0 u' <=>
                     ?hh dv. hh IN cohcarrier_tw_units p
                                     (cohcarrier_tw_level N Q) (Tp UNION Q) /\
                             dv IN D /\
                             u = ring_mul
                                   (integer_mod_ring(cohcarrier_tw_level N Q))
                                   hh
                                   (ring_mul
                                     (integer_mod_ring
                                        (cohcarrier_tw_level N Q)) dv u'))) /\
        (!be. be IN Eb ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) /\
        (!bx. gb bx IN group_carrier
                        (unit_group(integer_mod_ring
                                      (cohcarrier_tw_level N Q)))) /\
        (!be. be IN Eb
              ==> group_mul
                    (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                    (gb be)
                    (group_inv
                      (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                      (rep0 be)) IN
                  cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                    (Tp UNION Q)) /\
        gb (\i. 0) = ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) /\
        (!bx x. x < rr
                ==> gb (\i. if i = x then bx i + 1 else bx i) =
                    ring_mul (integer_mod_ring(cohcarrier_tw_level N Q))
                      (gb (\i. if i = x then 1 else 0)) (gb bx)) /\
        (!i. i < rr
             ==> ring_pow (integer_mod_ring(cohcarrier_tw_level N Q))
                   (gb (\j. if j = i then 1 else 0)) (p EXP ex i) IN
                 cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                   (Tp UNION Q)) /\
        (!be. be IN Eb ==> !i. ~(i < rr) ==> be i = 0) /\
        (!j. j < nn ==> yy j IN b) /\
        (!y. y IN b ==> ?!j. j < nn /\ yy j = y) /\
        ring_homomorphism
          (Ri,cohcarrier_tw_char_hecke_ring r p N Tp Q Sp k alg th D psi) h /\
        ring_homomorphism (r,Ri) iota /\
        (!a. a IN ring_carrier r
             ==> h (iota a) =
                 RESTRICTION
                  (group_carrier
                    (FST(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                           D psi)))
                  (SND(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                         D psi)
                     (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k
                        alg th (poly_const r a)))) /\
        (!i. i < rr
             ==> t i IN ring_carrier Ri /\
                 h (t i) =
                 RESTRICTION
                  (group_carrier
                    (FST(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                           D psi)))
                  (SND(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                         D psi)
                     (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k
                        alg th
                        (poly_var r
                          (INR (gb (\j. if j = i then 1 else 0)))))))
        ==> let Ar = cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) Sp k
                       alg th
            and ML = cohcarrier_tw_ml r p N Tp Q Sp k alg th
            and MP = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi
            and nspn = cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi
            and frc = cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k
                       alg th in
            ?e' v.
               module Ri (FST MP,e') /\
               module r (FST MP,(\a x. e' (iota a) x)) /\
               (!a. a IN ring_carrier Ri
                    ==> ?P. P IN ring_carrier Ar /\
                            RESTRICTION (group_carrier(FST MP)) (SND MP P) =
                            h a) /\
               (!a P x. a IN ring_carrier Ri /\ P IN ring_carrier Ar /\
                        RESTRICTION (group_carrier(FST MP)) (SND MP P) = h a /\
                        x IN group_carrier(FST MP)
                        ==> e' a x = SND MP P x) /\
               (!j. j < nn ==> v j IN group_carrier(FST MP)) /\
               (!x. x IN group_carrier(FST MP)
                    ==> ?!cf. EXTENSIONAL (Eb CROSS {j | j < nn}) cf /\
                              (!z. z IN Eb CROSS {j | j < nn}
                                   ==> cf z IN ring_carrier r) /\
                              x = group_sum (FST MP) (Eb CROSS {j | j < nn})
                                   (\z. e' (iota (cf z))
                                         (e' (ring_product Ri {i | i < rr}
                                               (\i. ring_pow Ri (t i)
                                                      (FST z i)))
                                             (v (SND z))))) /\
               (!i x. i < rr /\ x IN group_carrier(FST MP)
                      ==> e' (ring_pow Ri (t i) (p EXP ex i)) x = x) /\
               (!be y. be IN Eb /\ y IN group_carrier(FST MP)
                       ==> e' (ring_product Ri {i | i < rr}
                                 (\i. ring_pow Ri (t i) (be i))) y =
                           SND MP (frc (poly_var r (INR (gb be)))) y) /\
               (!a y. a IN ring_carrier r /\ y IN group_carrier(FST MP)
                      ==> e' (iota a) y = SND MP (frc (poly_const r a)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["l0"; "ldiv"; "fk"; "alg"; "thc"; "fb"; "dsub"; "d1"; "dmul"; "psc";
    "ps1"; "psh"; "fe"; "cle"; "cli"; "rep"; "gbu"; "gbr"; "gb0"; "gbs";
    "gbp"; "box"; "y1"; "y2"; "hh"; "iota"; "hio"; "ht"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
                 `D:int->bool`; `psi:int->R`] ML_IA_CHARQ) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["modL"; "sub"; "modP"; "ab"; "qc"; "qs"; "qa"; "qg"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`;
                 `D:int->bool`; `psi:int->R`] ML_IA_CHARQ_DIAM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["frd"; "mpm"; "mph"; "pop"; "img"; "tpc"; "tph"; "tpm"; "tpi"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `D:int->bool`;
    `psi:int->R`; `D0:int->bool`; `b:mlia_ml->bool`; `Eb:(num->num)->bool`;
    `cl0:int->num->num`; `rep0:(num->num)->int`; `gb:(num->num)->int`;
    `yy:num->mlia_ml`; `nn:num`] ML_IA_QB) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN(LABEL_TAC "bas") THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`; `th:num+int->K`]
     ML_IA_FR_CARRIER) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frg") (LABEL_TAC "frc")) THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`; `th:num+int->K`]
     ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(LABEL_TAC "sch" o CONJUNCT1) THEN
  USE_THEN "fb" (MP_TAC o GEN_REWRITE_RULE I [cohcarrier_tw_free_basis]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["fd0"; "fbf"; "d0s"; "d0u"; "bsub"; "bun"]) THEN
  SUBGOAL_THEN
   `!j. j < nn
        ==> right_coset
              (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th))
              (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)
              ((yy:num->mlia_ml) j) IN
            group_carrier
             (FST(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi))`
  (LABEL_TAC "vc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "qc" MATCH_MP_TAC THEN
    USE_THEN "bsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "y1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!bx. ring_unit (integer_mod_ring (cohcarrier_tw_level N Q))
                   ((gb:(num->num)->int) bx)`
  (LABEL_TAC "gbu2") THENL
   [X_GEN_TAC `bx:num->num` THEN
    USE_THEN "gbu" (MP_TAC o SPEC `bx:num->num`) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg th`;
    `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           th D psi)`;
    `cohcarrier_gens (cohcarrier_tw_level N Q) Sp`;
    `\x. SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring)
               alg th D psi)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th
               (poly_var r x))`;
    `\x. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r x)`;
    `\a. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_const r a)`;
    `integer_mod_ring (cohcarrier_tw_level N Q)`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `\d. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg th (poly_var r (INR d))`;
    `Ri:C ring`; `h:C->mlia_mp->mlia_mp`; `iota:R->C`; `t:num->C`;
    `gb:(num->num)->int`; `Eb:(num->num)->bool`;
    `\j:num. right_coset
              (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th))
              (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)
              ((yy:num->mlia_ml) j)`;
    `rr:num`; `nn:num`; `p:num`; `ex:num->num`] ML_IA_RINF_ABS) THEN
  REWRITE_TAC[PAIR] THEN BETA_TAC THEN
  REWRITE_TAC[GSYM cohcarrier_tw_char_hecke_ring] THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':C->mlia_mp->mlia_mp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e':C->mlia_mp->mlia_mp` THEN
  EXISTS_TAC
   `\j:num. right_coset
             (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th))
             (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi)
             ((yy:num->mlia_ml) j)` THEN
  BETA_TAC THEN ml_ia_conjs_tac []);;

(* THE RANK: the number nn of elements of the basis b of the Taylor-Wiles    *)
(* module over the group ring is the rank n0 of the trivial-character        *)
(* quotient at level N, and is not 0. The lemma ML_IAC_RA99_G4E computes it  *)
(* from a module structure on the trivial-character quotient M0 in which     *)
(* monomials act as the diamonds at Q; here that structure is the one of     *)
(* the localized polynomial ring itself (ML_IA_RINF with the identity on     *)
(* operators), so no map from the slices ring to the Hecke ring of M0 is     *)
(* needed.                                                                   *)

let ML_IA_RANK = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K)
    (thetabar:num+int->K) n (al:num->K) (D0:int->bool) (b:mlia_ml->bool)
    (Eb:(num->num)->bool) (cl0:int->num->num) (rep0:(num->num)->int)
    (gb:(num->num)->int) (yy:num->mlia_ml) nn rr (ex:num->num).
        ~(N = 0) /\ nproduct Tp I divides N /\
        (!v. v IN Tp ==> v divides N) /\
        ~(cohcarrier_tw_level N Q = 0) /\
        (!v. v IN Tp UNION Q ==> v divides cohcarrier_tw_level N Q) /\
        (!q. q IN Q ==> coprime(q,N)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
             ==> ia_tw_theta thetabar Q al x IN ring_carrier k) /\
        (!x. x IN cohcarrier_gens N Sp ==> thetabar x IN ring_carrier k) /\
        ia_modular_level r N Sp k alg thetabar /\
        ia_tw_coinv_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
        ia_tw_qold_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
        1 <= n /\ tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
        ~(ring_1 r = ring_0 r) /\ ~(p = 0) /\
        cohcarrier_tw_free_basis r p N Tp Q Sp k alg
          (ia_tw_theta thetabar Q al) D0 b /\
        Eb = {be | (!i. i < rr ==> be i < p EXP ex i) /\
                   (!i. ~(i < rr) ==> be i = 0)} /\
        FINITE Eb /\
        (!u. u IN group_carrier
                   (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
             ==> cl0 u IN Eb) /\
        (!u u'. u IN group_carrier
                     (unit_group(integer_mod_ring(cohcarrier_tw_level N Q))) /\
                u' IN group_carrier
                       (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                ==> (cl0 u = cl0 u' <=>
                     ?hh dv. hh IN cohcarrier_tw_units p
                                     (cohcarrier_tw_level N Q) (Tp UNION Q) /\
                             dv IN cohcarrier_tw_diamonds_at
                                     (cohcarrier_tw_level N Q) Tp /\
                             u = ring_mul
                                   (integer_mod_ring(cohcarrier_tw_level N Q))
                                   hh
                                   (ring_mul
                                     (integer_mod_ring
                                        (cohcarrier_tw_level N Q)) dv u'))) /\
        (!be. be IN Eb ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) /\
        (!bx. gb bx IN group_carrier
                        (unit_group(integer_mod_ring
                                      (cohcarrier_tw_level N Q)))) /\
        (!bx. gb bx IN
              cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Q) /\
        (!be. be IN Eb ==> cl0 (gb be) = be) /\
        (!be. be IN Eb
              ==> group_mul
                    (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                    (gb be)
                    (group_inv
                      (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
                      (rep0 be)) IN
                  cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                    (Tp UNION Q)) /\
        (!bx x. x < rr
                ==> gb (\i. if i = x then bx i + 1 else bx i) =
                    ring_mul (integer_mod_ring(cohcarrier_tw_level N Q))
                      (gb (\i. if i = x then 1 else 0)) (gb bx)) /\
        gb (\i. 0) = ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) /\
        (!i. i < rr
             ==> ring_pow (integer_mod_ring(cohcarrier_tw_level N Q))
                   (gb (\j. if j = i then 1 else 0)) (p EXP ex i) IN
                 cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                   (Tp UNION Q)) /\
        (!j. j < nn ==> yy j IN b) /\
        (!y. y IN b ==> ?!j. j < nn /\ yy j = y)
        ==> let MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) Sp k
                        alg thetabar
            and frN = cohcarrier_ml_at_frac r N Sp k alg thetabar in
            module_dimension r
             (quotient_module (FST MLN,(\c. SND MLN (frN (poly_const r c))))
               (group_carrier(subgroup_generated (FST MLN)
                  {z | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                             x IN group_carrier(FST MLN) /\
                             z = group_mul (FST MLN)
                                  (SND MLN (frN (poly_var r (INR d))) x)
                                  (group_inv (FST MLN) x)}))) = nn /\
            ~(nn = 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["n0"; "tpd"; "tpv"; "l0"; "ldiv"; "qn"; "fk"; "alg"; "thc"; "thn";
    "mod"; "coinv"; "qold"; "n1"; "tw"; "al"; "r10"; "p0"; "fb"; "eb0";
    "fe"; "cle"; "cli"; "rep"; "gbu"; "gbq"; "clg"; "gbr"; "gbs"; "gb0";
    "gbp"; "y1"; "y2"]) THEN
  REMOVE_THEN "eb0" (LABEL_TAC "eb" o SYM) THEN
  SUBGOAL_THEN `!be:num->num. be IN Eb ==> !i. ~(i < rr) ==> be i = 0`
  (LABEL_TAC "box") THENL
   [USE_THEN "eb" (fun th -> REWRITE_TAC[SYM th; IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cohcarrier_tw_level N Q`; `Tp:num->bool`]
     COHCARRIER_TW_DIAMONDS_AT_SUBGROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "sg")] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp SUBSET
    group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`
  (LABEL_TAC "dsub") THENL
   [REWRITE_TAC[cohcarrier_tw_diamonds_at; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (integer_mod_ring(cohcarrier_tw_level N Q)) IN
    cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`
  (LABEL_TAC "d1") THENL
   [USE_THEN "sg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d d'. d IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp /\
           d' IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp
           ==> ring_mul (integer_mod_ring(cohcarrier_tw_level N Q)) d d' IN
               cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`
  (LABEL_TAC "dcl") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`;
                   `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
                   `d:int`; `d':int`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta (thetabar:num+int->K) Q al`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `\d:int. ring_1 (r:R ring)`] ML_IA_CHARQ_DIAM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["frd"; "mpm"; "mph"; "pop"; "img"; "tpc"; "tph"; "tpm"; "tpi"]) THEN
  SUBGOAL_THEN
   `!i. i < rr
        ==> cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
              (k:K ring) alg (ia_tw_theta thetabar Q al)
              (poly_var r (INR ((gb:(num->num)->int)
                                  (\j. if j = i then 1 else 0)))) IN
            ring_carrier(cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q)
                           Sp k alg (ia_tw_theta thetabar Q al))`
  (LABEL_TAC "t0c") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "frd" MATCH_MP_TAC THEN
    USE_THEN "gbu" (MP_TAC o SPEC `(\j. if j = i then 1 else 0):num->num`)
    THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`;
                 `ia_tw_theta (thetabar:num+int->K) Q al`]
     ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(LABEL_TAC "sch" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg (ia_tw_theta thetabar Q al)`;
    `\i:num. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
               (k:K ring) alg (ia_tw_theta thetabar Q al)
               (poly_var r (INR ((gb:(num->num)->int)
                                   (\j. if j = i then 1 else 0))))`;
    `rr:num`] ML_IAC_RA93_TB) THEN
  BETA_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts ["tbc"; "tb0"; "tbs"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta (thetabar:num+int->K) Q al`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `\d:int. ring_1 (r:R ring)`; `D0:int->bool`; `b:mlia_ml->bool`;
    `Eb:(num->num)->bool`; `cl0:int->num->num`; `rep0:(num->num)->int`;
    `gb:(num->num)->int`; `yy:num->mlia_ml`; `nn:num`; `rr:num`;
    `ex:num->num`;
    `cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg (ia_tw_theta thetabar Q al)`;
    `\a. RESTRICTION
          (group_carrier
            (FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp
                   (k:K ring) alg (ia_tw_theta thetabar Q al)
                   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                   (\d. ring_1 r))))
          (SND(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg
                 (ia_tw_theta thetabar Q al)
                 (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                 (\d. ring_1 r)) a)`;
    `\c. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg (ia_tw_theta thetabar Q al) (poly_const r c)`;
    `\i:num. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
               (k:K ring) alg (ia_tw_theta thetabar Q al)
               (poly_var r (INR ((gb:(num->num)->int)
                                   (\j. if j = i then 1 else 0))))`]
   ML_IA_RINF) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REWRITE_TAC[RING_1];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dcl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RING_MUL_LID; RING_1]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "t0c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `e':mlia_ar->mlia_mp->mlia_mp`
    (X_CHOOSE_THEN `v:num->mlia_mp` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `Sp:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`; `al:num->K`;
    `cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
       (k:K ring) alg (ia_tw_theta thetabar Q al)`;
    `\c. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
           (k:K ring) alg (ia_tw_theta thetabar Q al) (poly_const r c)`;
    `e':mlia_ar->mlia_mp->mlia_mp`;
    `\i:num. cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
               (k:K ring) alg (ia_tw_theta thetabar Q al)
               (poly_var r (INR ((gb:(num->num)->int)
                                   (\j. if j = i then 1 else 0))))`;
    `\bx:num->num.
        ring_product
         (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
            (k:K ring) alg (ia_tw_theta thetabar Q al))
         {i | i < rr}
         (\i. ring_pow
               (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) Sp k alg
                  (ia_tw_theta thetabar Q al))
               (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg
                  (ia_tw_theta thetabar Q al)
                  (poly_var r (INR ((gb:(num->num)->int)
                                      (\j. if j = i then 1 else 0)))))
               (bx i))`;
    `rr:num`; `ex:num->num`; `Eb:(num->num)->bool`; `v:num->mlia_mp`;
    `nn:num`; `gb:(num->num)->int`] ML_IAC_RA99_G4E) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [GEN_TAC THEN REFL_TAC;
      USE_THEN "eb" (ACCEPT_TAC o SYM);
      MATCH_MP_TAC ML_IAC_RA99_CL_DECOMP THEN
      EXISTS_TAC `cl0:int->num->num` THEN ml_ia_conjs_tac []];
    DISCH_THEN MATCH_ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE PATCHING DATA (the local theorems ra113_f1 and ra108_f1 of iaavoid.ml *)
(* with the psi-quotient in the place of the trivial-character quotient).    *)
(* Under                                                                     *)
(* the hypotheses of the head and "not modular of level N DIV v0": for       *)
(* every n the psi-quotient G of the Taylor-Wiles module of a Taylor-Wiles   *)
(* set of level n + 1 is a module over the slices ring Rinf and, through a   *)
(* local homomorphism hs of the power series ring J in rr variables, free    *)
(* of rank n0 over J modulo an ideal js inside the n-th power of the         *)
(* maximal ideal; and the discriminant Dc maps G into lam G.                 *)
(* ========================================================================= *)

let ML_IA_PATCH = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K)
    (thetabar:num+int->K) v0 (psi:int->R) (rr:num) nu (lam:R) (ks:X->bool)
    (xv:X->R) (y:X->num->V) (sv:V->bool) (a0:X).
      prime p /\ field k /\ ring_homomorphism (r,k) alg /\ ia2_ca_hyp r /\
      ~ring_unit r (ring_of_num r p) /\
      (!x:num+int. thetabar x IN ring_carrier k) /\
      qbar_setting qb /\
      vring r nu /\ lam IN vfilt r nu 1 /\ FINITE ks /\ FINITE sv /\
      (!a b i j. a IN ks /\ b IN ks /\ i IN 1..6 /\ j IN 1..6 /\
                 y a i = y b j
                 ==> a = b /\ i = j) /\
      (!a i. a IN ks /\ i IN 1..6 ==> y a i IN sv) /\
      (!a. a IN ks
           ==> xv a IN ring_carrier r /\ ~(xv a = ring_1 r) /\
               ring_div r (ring_sub r (ring_1 r) (xv a)) (ring_of_num r 2) IN
               vfilt r nu 1) /\
      a0 IN ks /\
      3 * CARD ks +
      CARD {z | z IN sv /\ ~(?a i. a IN ks /\ i IN 1..6 /\ z = y a i)} <= rr /\
      ~(N = 0) /\
      (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
      v0 IN Tp /\ v0 IN Sp /\
      ((v0:num) == 1) (mod p) /\
      ring_divides r lam (ring_of_num r (v0 - 1)) /\
      (!l. prime l /\ l divides N * p
           ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                 {ring_of_num qb l} IN Sg) /\
      ia_theta_frob qb rb k Sp thetabar /\
      ia_modular_level r N Sp k alg thetabar /\
      (!d. psi d IN ring_carrier r) /\
      (!d d'. (d == d') (mod &(nproduct Tp I)) ==> psi d = psi d') /\
      (!d d'. coprime(d,&(nproduct Tp I)) /\ coprime(d',&(nproduct Tp I))
              ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
      psi (&1) = ring_1 r /\
      (?e. !d. coprime(d,&(nproduct Tp I))
               ==> ring_pow r (psi d) (p EXP e) = ring_1 r) /\
      (!d. coprime(d,&(nproduct Tp I))
           ==> ring_divides r lam (ring_sub r (psi d) (ring_1 r))) /\
      ia_tw_free_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_free_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ia_tw_coinv_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_coinv_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ia_tw_qold_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_qold_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ml_ia_steinberg_hyp qb rb Sg r p N Tp Sp k alg thetabar v0 lam /\
      ml_ia_psi_rep_hyp qb rb Sg r p N Tp Sp k alg thetabar psi
        (scalar_slices_ring r sv ks xv y)
        (ring_coset (powser_ring r sv)
           (ideal_generated (powser_ring r sv)
              (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
           (poly_mul r (poly_const r (ring_of_num r 4))
              (poly_add r
                 (poly_mul r (poly_var r (y a0 4)) (poly_var r (y a0 4)))
                 (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6))))))
        (\c. ring_coset (powser_ring r sv)
               (ideal_generated (powser_ring r sv)
                  (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
               (poly_const r c))
        rr v0 /\
      ~ia_modular_level r (N DIV v0) Sp k alg thetabar
      ==> let Rinf = scalar_slices_ring r sv ks xv y
          and MLN = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) Sp k alg
                      thetabar
          and frN = cohcarrier_ml_at_frac r N Sp k alg thetabar in
          let mR = {x | x IN ring_carrier Rinf /\ ~ring_unit Rinf x}
          and Dc = ring_coset (powser_ring r sv)
                     (ideal_generated (powser_ring r sv)
                        (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
                     (poly_mul r (poly_const r (ring_of_num r 4))
                        (poly_add r
                           (poly_mul r (poly_var r (y a0 4))
                                       (poly_var r (y a0 4)))
                           (poly_mul r (poly_var r (y a0 5))
                                       (poly_var r (y a0 6)))))
          and gl = ring_coset (powser_ring r sv)
                     (ideal_generated (powser_ring r sv)
                        (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
                     (poly_const r lam)
          and n0 = module_dimension r
                    (quotient_module
                      (FST MLN,(\c. SND MLN (frN (poly_const r c))))
                      (group_carrier(subgroup_generated (FST MLN)
                         {z | ?d x. d IN cohcarrier_tw_diamonds_at N Tp /\
                                    x IN group_carrier(FST MLN) /\
                                    z = group_mul (FST MLN)
                                         (SND MLN (frN (poly_var r (INR d))) x)
                                         (group_inv (FST MLN) x)}))) in
          !n:num.
            ?(G:mlia_mp group) (e':(((V->num)->R)->bool)->mlia_mp->mlia_mp)
             (hs:((num->num)->R)->((V->num)->R)->bool) (bs:num->mlia_mp).
              let js = {q | q IN ring_carrier
                                   (powser_ring r {i:num | i < rr}) /\
                            !x. x IN group_carrier G
                                ==> e' (hs q) x = group_id G} in
              ring_ideal (powser_ring r {i:num | i < rr}) js /\
              js SUBSET
              ideal_pow (powser_ring r {i:num | i < rr})
                {q | q IN ring_carrier (powser_ring r {i:num | i < rr}) /\
                     q monomial_1 IN {a | a IN ring_carrier r /\
                                          ~ring_unit r a}} n /\
              ring_homomorphism(powser_ring r {i:num | i < rr},Rinf) hs /\
              (!q. q IN ring_carrier (powser_ring r {i:num | i < rr}) /\
                   q monomial_1 IN {a | a IN ring_carrier r /\ ~ring_unit r a}
                   ==> hs q IN mR) /\
              module Rinf (G,e') /\
              (!i. i < n0 ==> bs i IN group_carrier G) /\
              (!x. x IN group_carrier G
                   ==> ?c. (!i. i < n0
                                ==> c i IN ring_carrier
                                      (powser_ring r {i:num | i < rr})) /\
                           x = group_sum G {i:num | i < n0}
                                 (\i. e' (hs (c i)) (bs i))) /\
              (!c. (!i. i < n0
                        ==> c i IN ring_carrier
                              (powser_ring r {i:num | i < rr}))
                   ==> (group_sum G {i:num | i < n0}
                          (\i. e' (hs (c i)) (bs i)) = group_id G <=>
                        !i. i < n0 ==> c i IN js)) /\
              (!x. x IN group_carrier G
                   ==> ?w. w IN group_carrier G /\ e' Dc x = e' gl w) /\
              ~(n0 = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN X_GEN_TAC `n:num` THEN
  (* The Taylor-Wiles set of level n + 1, the roots, the data of the         *)
  (* hypothesis on the representation.                                       *)
  ml_ia_hyp_tac "ml_ia_psi_rep_hyp"
   (MP_TAC o SPEC `SUC n` o GEN_REWRITE_RULE I [ml_ia_psi_rep_hyp]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "tw") (CONJUNCTS_THEN2 (LABEL_TAC "card")
     (CONJUNCTS_THEN2 (LABEL_TAC "disj") (LABEL_TAC "rep"))))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
                 `k:K ring`; `p:num`; `SUC n`; `Q:num->bool`; `Sp:num->bool`;
                 `thetabar:num+int->K`] ML_IAC_RA83_ALPHA_EXISTS) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:num->K` (LABEL_TAC "al")) THEN
  USE_THEN "rep" (MP_TAC o SPEC `al:num->K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(((V->num)->R)->bool)->mlia_mp->mlia_mp`
   (X_CHOOSE_THEN `j:(mlia_ml->mlia_ml)->bool`
     (X_CHOOSE_THEN `rho:(A->A)->(mlia_ml->mlia_ml)^2^2`
       (ml_ia_label_conjuncts
         ["hh"; "hio"; "hpre"; "jmax"; "grep"; "frob"; "dcl"])))) THEN
  (* The level: the enumeration of Q, the product of Tp, divisibilities.     *)
  SUBGOAL_THEN `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tw" MP_TAC THEN REWRITE_TAC[tw_set] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:num->bool`; `rr:num`; `p:num`] ML_IAC_RA107_QENUM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qe:num->num` (X_CHOOSE_THEN `ex:num->num`
   (X_CHOOSE_THEN `mq:num->num` (X_CHOOSE_THEN `gq:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "qim" o SYM) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`] ML_IAC_RA107_TP) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN Tp ==> prime t) /\ (!v. v IN Tp ==> v divides N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPEC `t:num` th) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[] THEN NO_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
                 `Sg:(A->bool)->bool`; `p:num`; `SUC n`; `Q:num->bool`;
                 `N:num`] ML_IAC_RA107_QN) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; DISCH_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
                 `Sg:(A->bool)->bool`; `p:num`; `SUC n`; `Q:num->bool`;
                 `N:num`; `N:num`; `Tp:num->bool`] ML_IAC_RA82_TW_SIDE) THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REWRITE_TAC[DIVIDES_REFL];
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)];
    STRIP_TAC] THEN
  (* The basis of the Taylor-Wiles module over the group ring.               *)
  FIRST_ASSUM(MP_TAC o SPECL [`SUC n`; `Q:num->bool`; `al:num->K`] o
    GEN_REWRITE_RULE I [ia_tw_free_hyp] o check (fun th -> concl th =
     `ia_tw_free_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
        (r:R ring) p N Tp Sp (k:K ring) alg thetabar`)) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac [ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_tw_free] THEN
  DISCH_THEN(X_CHOOSE_THEN `D0:int->bool`
   (X_CHOOSE_THEN `b:mlia_ml->bool` (LABEL_TAC "fb"))) THEN
  USE_THEN "fb" (MP_TAC o GEN_REWRITE_RULE I [cohcarrier_tw_free_basis]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `thetabar:num+int->K`; `Q:num->bool`;
                 `al:num->K`] ML_IAC_RA82_THETA_CARRIER) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; DISCH_THEN(LABEL_TAC "thall")] THEN
  SUBGOAL_THEN
   `(!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp
         ==> ia_tw_theta (thetabar:num+int->K) Q al x IN
             ring_carrier (k:K ring)) /\
    (!x. x IN cohcarrier_gens N Sp
         ==> (thetabar:num+int->K) x IN ring_carrier (k:K ring))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* The coefficient ring and the slices ring.                               *)
  ml_ia_hyp_tac "ia2_ca_hyp"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  SUBGOAL_THEN
   `maximal_ideal (r:R ring) {a | a IN ring_carrier r /\ ~ring_unit r a}`
  ASSUME_TAC THENL
   [REWRITE_TAC[MAXIMAL_IDEAL_NONUNITS; GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam:R) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(lam:R) IN vfilt r nu 1` THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 (r:R ring) = ring_0 r) /\ ~(p = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `sv:V->bool`; `ks:X->bool`; `xv:X->R`;
                 `y:X->num->V`] ML_IAC_RA107_CS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "csim")) THEN
  SUBGOAL_THEN
   `ring_homomorphism (r,scalar_slices_ring (r:R ring) (sv:V->bool)
                          (ks:X->bool) xv y)
      (\c. ring_coset (powser_ring r sv)
             (ideal_generated (powser_ring r sv)
                (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                         a IN ks}))
             (poly_const r c))`
  (LABEL_TAC "iota") THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `powser_ring (r:R ring) (sv:V->bool)`;
      `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
      `poly_const (r:R ring):R->(V->num)->R`;
      `ring_coset (powser_ring (r:R ring) (sv:V->bool))
         (ideal_generated (powser_ring r sv)
            (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                     a IN ks}))`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST; o_DEF];
    ALL_TAC] THEN
  (* The classes of the units, the generators of the diamonds at Q, the      *)
  (* enumeration of the basis.                                               *)
  MP_TAC(ISPECL
   [`p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `rr:num`;
    `qe:num->num`; `ex:num->num`; `mq:num->num`; `gq:num->num`;
    `D0:int->bool`;
    `{be:num->num | (!i. i < rr ==> be i < p EXP ex i) /\
                    (!i. ~(i < rr) ==> be i = 0)}`;
    `cohcarrier_tw_level N Q`] ML_IAC_RA99_CLASSES3) THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REFL_TAC; CONV_TAC SYM_CONV THEN USE_THEN "qim" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cl0:int->num->num`
     (X_CHOOSE_THEN `rep0:(num->num)->int`
       (X_CHOOSE_THEN `gb:(num->num)->int` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`b:mlia_ml->bool`; `CARD(b:mlia_ml->bool)`]
     HAS_SIZE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yy:num->mlia_ml` STRIP_ASSUME_TAC) THEN
  (* The character psi on the diamonds at Tp.                                *)
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `cohcarrier_tw_level N Q`; `Tp:num->bool`;
    `Tp UNION Q:num->bool`; `psi:int->R`; `lam:R`] ML_IA_PSI_DIAMONDS) THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REWRITE_TAC[cohcarrier_tw_level] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `e:num` THEN FIRST_ASSUM ACCEPT_TAC;
      SET_TAC[]];
    STRIP_TAC] THEN
  (* The diamonds in the Hecke ring of the psi-quotient; the map hs from     *)
  (* the power series ring: the diamonds at Q and their inverses have        *)
  (* preimages under h.                                                      *)
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta (thetabar:num+int->K) Q al`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `psi:int->R`] ML_IA_CHARQ_DIAM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["frd"; "mpm"; "mph"; "pop"; "img"; "tpc"; "tph"; "tpm"; "tpi"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `sv:V->bool`;
    `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
    `cohcarrier_tw_char_hecke_ring (r:R ring) p N Tp Q Sp (k:K ring) alg
       (ia_tw_theta thetabar Q al)
       (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi`;
    `ring_coset (powser_ring (r:R ring) (sv:V->bool))
       (ideal_generated (powser_ring r sv)
          (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                   a IN ks}))`;
    `h:(((V->num)->R)->bool)->mlia_mp->mlia_mp`; `rr:num`;
    `\i:num.
        RESTRICTION
         (group_carrier
           (FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring)
                  alg (ia_tw_theta thetabar Q al)
                  (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                  psi)))
         (SND(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg
                (ia_tw_theta thetabar Q al)
                (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg
               (ia_tw_theta thetabar Q al)
               (poly_var r (INR ((gb:(num->num)->int)
                                   (\j. if j = i then 1 else 0))))))`]
   ML_IA_HS_DATA) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ml_ia_conjs_tac
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tpi" (MP_TAC o SPEC
        `(gb:(num->num)->int) (\j. if j = i then 1 else 0)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d':int` STRIP_ASSUME_TAC) THEN
      USE_THEN "hpre" (fun th ->
        MP_TAC(SPEC `d':int` th) THEN
        MP_TAC(SPEC `(gb:(num->num)->int) (\j. if j = i then 1 else 0)` th))
      THEN ANTS_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t1:((V->num)->R)->bool` STRIP_ASSUME_TAC) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t2:((V->num)->R)->bool` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`t1:((V->num)->R)->bool`; `t2:((V->num)->R)->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hs:((num->num)->R)->((V->num)->R)->bool`
   (X_CHOOSE_THEN `t:num->((V->num)->R)->bool`
     (X_CHOOSE_THEN `w:num->R`
       (ml_ia_label_conjuncts ["hsh"; "hsc"; "hsq"; "tw4"])))) THEN
  (* The module over the slices ring on the psi-quotient.                    *)
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta (thetabar:num+int->K) Q al`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `psi:int->R`; `D0:int->bool`; `b:mlia_ml->bool`;
    `{be:num->num | (!i. i < rr ==> be i < p EXP ex i) /\
                    (!i. ~(i < rr) ==> be i = 0)}`;
    `cl0:int->num->num`; `rep0:(num->num)->int`; `gb:(num->num)->int`;
    `yy:num->mlia_ml`; `CARD(b:mlia_ml->bool)`; `rr:num`; `ex:num->num`;
    `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
    `h:(((V->num)->R)->bool)->mlia_mp->mlia_mp`;
    `\c. ring_coset (powser_ring (r:R ring) (sv:V->bool))
           (ideal_generated (powser_ring r sv)
              (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                       a IN ks}))
           (poly_const r c)`;
    `t:num->((V->num)->R)->bool`] ML_IA_RINF) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tw4" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':(((V->num)->R)->bool)->mlia_mp->mlia_mp`
   (X_CHOOSE_THEN `v:num->mlia_mp`
     (ml_ia_label_conjuncts
       ["emod"; "ermod"; "epre"; "eact"; "vc"; "ebas"; "epow"; "etb";
        "eio"]))) THEN
  (* The rank.                                                               *)
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `Sp:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `SUC n`; `al:num->K`;
    `D0:int->bool`; `b:mlia_ml->bool`;
    `{be:num->num | (!i. i < rr ==> be i < p EXP ex i) /\
                    (!i. ~(i < rr) ==> be i = 0)}`;
    `cl0:int->num->num`; `rep0:(num->num)->int`; `gb:(num->num)->int`;
    `yy:num->mlia_ml`; `CARD(b:mlia_ml->bool)`; `rr:num`; `ex:num->num`]
   ML_IA_RANK) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac [ARITH_TAC; REFL_TAC]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  (* The witnesses; the facts on J from the lemma ML_IAC_RA98_G4.            *)
  MAP_EVERY EXISTS_TAC
   [`FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           (ia_tw_theta thetabar Q al)
           (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi)`;
    `e':(((V->num)->R)->bool)->mlia_mp->mlia_mp`;
    `hs:((num->num)->R)->((V->num)->R)->bool`;
    `v:num->mlia_mp`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL
   [`scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
    `t:num->((V->num)->R)->bool`; `rr:num`] ML_IAC_RA93_TB) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "tw4" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(ml_ia_label_conjuncts ["tbc"; "tb0"; "tbs"]) THEN
  MP_TAC(ISPECL
   [`{be:num->num | (!i. i < rr ==> be i < p EXP ex i) /\
                    (!i. ~(i < rr) ==> be i = 0)}`;
    `rr:num`; `p:num`; `ex:num->num`] ML_IAC_RA94_BOX_FACTS) THEN
  ANTS_TAC THENL [REFL_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `nu:R->num`; `ks:X->bool`; `xv:X->R`;
                 `y:X->num->V`; `sv:V->bool`; `rr:num`]
     ML_IAC_RA83_RINF_SIDE) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["rloc"; "rnoe"; "rmax"; "rcom"; "rfin"; "rdom"; "rhp"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `rr:num`;
    `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
    `hs:((num->num)->R)->((V->num)->R)->bool`;
    `t:num->((V->num)->R)->bool`;
    `\bx:num->num.
        ring_product (scalar_slices_ring (r:R ring) (sv:V->bool)
                        (ks:X->bool) xv y) {i | i < rr}
         (\i. ring_pow (scalar_slices_ring r sv ks xv y)
                ((t:num->((V->num)->R)->bool) i) (bx i))`;
    `w:num->R`;
    `{be:num->num | (!i. i < rr ==> be i < p EXP ex i) /\
                    (!i. ~(i < rr) ==> be i = 0)}`;
    `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
           (ia_tw_theta thetabar Q al)
           (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi)`;
    `\(c:R) (x:mlia_mp).
        (e':(((V->num)->R)->bool)->mlia_mp->mlia_mp)
          (ring_coset (powser_ring (r:R ring) (sv:V->bool))
             (ideal_generated (powser_ring r sv)
                (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                         a IN ks}))
             (poly_const r c)) x`;
    `e':(((V->num)->R)->bool)->mlia_mp->mlia_mp`; `CARD(b:mlia_ml->bool)`;
    `v:num->mlia_mp`;
    `{a | a IN ring_carrier (r:R ring) /\ ~ring_unit r a}`; `p:num`;
    `ex:num->num`; `n:num`] ML_IAC_RA98_G4) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ml_ia_conjs_tac
     [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "hsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tw4" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `SUC n <= m ==> n <= m`) THEN
      MATCH_MP_TAC ML_IAC_RA106_E_GE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `(qe:num->num) i`; `(mq:num->num) i`]
      THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "tw" MP_TAC THEN REWRITE_TAC[tw_set] THEN
        DISCH_THEN(MP_TAC o SPEC `(qe:num->num) i` o CONJUNCT2) THEN
        ANTS_TAC THENL
         [USE_THEN "qim" (SUBST1_TAC o SYM) THEN
          REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
          ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
        FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)];
      ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM]];
    ALL_TAC] THEN
  DISCH_THEN(ml_ia_label_conjuncts ["jid"; "jsub"; "jon"; "jker"]) THEN
  (* For the D-clause: the supposition gives M1 = 0, the Steinberg           *)
  (* hypothesis gives P M0 inside lam M0 for the Hecke polynomial P of the   *)
  (* discriminant at the Frobenius, hence P MP inside lam MP on the          *)
  (* psi-quotient MP (step L4), and h Dc is u times the operator of P.       *)
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
                 `Sp:num->bool`; `k:K ring`; `alg:R->K`;
                 `ia_tw_theta (thetabar:num+int->K) Q al`;
                 `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
                 `psi:int->R`] ML_IA_CHARQ) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(ml_ia_label_conjuncts
   ["modL"; "sub"; "modP"; "ab"; "qc"; "qs"; "qa"; "qg"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`;
                 `ia_tw_theta (thetabar:num+int->K) Q al`]
     ML_IA_FR_CARRIER) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frg") (LABEL_TAC "frc")) THEN
  MP_TAC(ISPECL [`r:R ring`; `sv:V->bool`; `ks:X->bool`; `xv:X->R`;
                 `y:X->num->V`; `a0:X`] ML_IAC_RA107_DIN) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "din1") (LABEL_TAC "din2")) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `v0:num`; `Sp:num->bool`; `k:K ring`;
    `alg:R->K`; `thetabar:num+int->K`; `SUC n`; `Q:num->bool`; `al:num->K`]
   ML_IAC_RA82_STEPC_LOWERED) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac [ARITH_TAC]; DISCH_TAC] THEN
  USE_THEN "dcl" (X_CHOOSE_THEN `va:A->bool` (X_CHOOSE_THEN `ma:A->bool`
   (X_CHOOSE_THEN `fa:A->A` (X_CHOOSE_THEN `Pd:mlia_ar`
     (X_CHOOSE_THEN `ud:mlia_mp->mlia_mp`
       (ml_ia_label_conjuncts
         ["dv"; "df"; "dP"; "dPe"; "du"; "dh"])))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `Sp:num->bool`; `k:K ring`;
    `alg:R->K`; `thetabar:num+int->K`; `v0:num`; `lam:R`; `SUC n`;
    `Q:num->bool`; `al:num->K`; `j:(mlia_ml->mlia_ml)->bool`;
    `rho:(A->A)->(mlia_ml->mlia_ml)^2^2`; `va:A->bool`; `ma:A->bool`;
    `fa:A->A`;
    `ring_sub
      (cohcarrier_tw_hecke_ring (r:R ring) p N Tp Q Sp (k:K ring) alg
         (ia_tw_theta thetabar Q al))
      (ring_pow (cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg
                   (ia_tw_theta thetabar Q al))
         (ring_matrix_trace
           (cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg
              (ia_tw_theta thetabar Q al))
           ((rho:(A->A)->(mlia_ml->mlia_ml)^2^2) fa)) 2)
      (ring_mul (cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg
                   (ia_tw_theta thetabar Q al))
         (ring_of_num (cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg
                         (ia_tw_theta thetabar Q al)) 4)
         (ring_matrix_det
           (cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg
              (ia_tw_theta thetabar Q al))
           (rho fa)))`] ML_IAC_RA82_STEPD) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ml_ia_conjs_tac [ARITH_TAC; REFL_TAC]; DISCH_THEN(LABEL_TAC "stepd")]
  THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `Sp:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta (thetabar:num+int->K) Q al`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp`;
    `psi:int->R`; `lam:R`; `Pd:mlia_ar`] ML_PSI_QUOTIENT_LAM) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:mlia_mp` THEN DISCH_TAC THEN
    USE_THEN "stepd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "plam")] THEN
  USE_THEN "du" MP_TAC THEN USE_THEN "img" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `Pu:mlia_ar`
   (CONJUNCTS_THEN2 (LABEL_TAC "due") (LABEL_TAC "dPu"))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "jid" ACCEPT_TAC;
    USE_THEN "jsub" ACCEPT_TAC;
    USE_THEN "hsh" ACCEPT_TAC;
    MP_TAC(ISPECL
     [`r:R ring`; `sv:V->bool`;
      `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
      `ring_coset (powser_ring (r:R ring) (sv:V->bool))
         (ideal_generated (powser_ring r sv)
            (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                     a IN ks}))`;
      `hs:((num->num)->R)->((V->num)->R)->bool`;
      `{a | a IN ring_carrier (r:R ring) /\ ~ring_unit r a}`;
      `{x | x IN ring_carrier (scalar_slices_ring (r:R ring) (sv:V->bool)
                                 (ks:X->bool) xv y) /\
            ~ring_unit (scalar_slices_ring r sv ks xv y) x}`;
      `rr:num`] ML_IAC_RA95_HS_IN_MR) THEN
    ANTS_TAC THENL [ml_ia_conjs_tac []; DISCH_THEN MATCH_ACCEPT_TAC];
    USE_THEN "emod" ACCEPT_TAC;
    USE_THEN "vc" MATCH_ACCEPT_TAC;
    USE_THEN "jon" MATCH_ACCEPT_TAC;
    USE_THEN "jker" MATCH_ACCEPT_TAC;
    MP_TAC(ISPECL
     [`cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) Sp
         (k:K ring) alg (ia_tw_theta thetabar Q al)`;
      `scalar_slices_ring (r:R ring) (sv:V->bool) (ks:X->bool) xv y`;
      `cohcarrier_tw_char_hecke_ring (r:R ring) p N Tp Q Sp (k:K ring) alg
         (ia_tw_theta thetabar Q al)
         (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi`;
      `FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
             (ia_tw_theta thetabar Q al)
             (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi)`;
      `SND(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp (k:K ring) alg
             (ia_tw_theta thetabar Q al)
             (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp) psi)`;
      `e':(((V->num)->R)->bool)->mlia_mp->mlia_mp`;
      `\a. RESTRICTION
            (group_carrier
              (FST(cohcarrier_tw_char_quotient (r:R ring) p N Tp Q Sp
                     (k:K ring) alg (ia_tw_theta thetabar Q al)
                     (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                     psi)))
            (SND(cohcarrier_tw_char_quotient r p N Tp Q Sp k alg
                   (ia_tw_theta thetabar Q al)
                   (cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) Tp)
                   psi) a)`;
      `h:(((V->num)->R)->bool)->mlia_mp->mlia_mp`;
      `ring_coset (powser_ring (r:R ring) (sv:V->bool))
         (ideal_generated (powser_ring r sv)
            (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                     a IN ks}))
         (poly_mul r (poly_const r (ring_of_num r 4))
            (poly_add r
               (poly_mul r (poly_var r (y a0 4)) (poly_var r (y a0 4)))
               (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6)))))`;
      `ring_coset (powser_ring (r:R ring) (sv:V->bool))
         (ideal_generated (powser_ring r sv)
            (UNIONS {slice_relations r ((xv:X->R) a) ((y:X->num->V) a) |
                     a IN ks}))
         (poly_const r lam)`;
      `Pd:mlia_ar`; `Pu:mlia_ar`;
      `cohcarrier_ml_at_frac (r:R ring) (cohcarrier_tw_level N Q) Sp
         (k:K ring) alg (ia_tw_theta thetabar Q al) (poly_const r lam)`]
     ML_IA_DCLAUSE) THEN
    REWRITE_TAC[PAIR] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [ml_ia_conjs_tac
       [USE_THEN "din2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "frc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "due" (SUBST1_TAC o SYM) THEN USE_THEN "dh" ACCEPT_TAC;
        USE_THEN "hio" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN MATCH_ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE CORRECTED HEAD OF THE IHARA-AVOIDANCE ROUTE, the last step: the       *)
(* patching data and the core lemma ML_IAC_RA70_IA give Dc^n0 in lam Rinf,   *)
(* against                                                                   *)
(* SCALAR_SLICES_DISC_NOT_NILPOTENT.                                         *)
(* ========================================================================= *)

let ML_IA_HEAD = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
    (Tp:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K)
    (thetabar:num+int->K) v0 (psi:int->R) (rr:num) nu (lam:R) (ks:X->bool)
    (xv:X->R) (y:X->num->V) (sv:V->bool) (a0:X).
      prime p /\ field k /\ ring_homomorphism (r,k) alg /\ ia2_ca_hyp r /\
      ~ring_unit r (ring_of_num r p) /\
      (!x:num+int. thetabar x IN ring_carrier k) /\
      qbar_setting qb /\
      vring r nu /\ lam IN vfilt r nu 1 /\ FINITE ks /\ FINITE sv /\
      (!a b i j. a IN ks /\ b IN ks /\ i IN 1..6 /\ j IN 1..6 /\
                 y a i = y b j
                 ==> a = b /\ i = j) /\
      (!a i. a IN ks /\ i IN 1..6 ==> y a i IN sv) /\
      (!a. a IN ks
           ==> xv a IN ring_carrier r /\ ~(xv a = ring_1 r) /\
               ring_div r (ring_sub r (ring_1 r) (xv a)) (ring_of_num r 2) IN
               vfilt r nu 1) /\
      a0 IN ks /\
      3 * CARD ks +
      CARD {z | z IN sv /\ ~(?a i. a IN ks /\ i IN 1..6 /\ z = y a i)} <= rr /\
      ~(N = 0) /\
      (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
      v0 IN Tp /\ v0 IN Sp /\
      ((v0:num) == 1) (mod p) /\
      ring_divides r lam (ring_of_num r (v0 - 1)) /\
      (!l. prime l /\ l divides N * p
           ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                 {ring_of_num qb l} IN Sg) /\
      ia_theta_frob qb rb k Sp thetabar /\
      ia_modular_level r N Sp k alg thetabar /\
      (!d. psi d IN ring_carrier r) /\
      (!d d'. (d == d') (mod &(nproduct Tp I)) ==> psi d = psi d') /\
      (!d d'. coprime(d,&(nproduct Tp I)) /\ coprime(d',&(nproduct Tp I))
              ==> psi (d * d') = ring_mul r (psi d) (psi d')) /\
      psi (&1) = ring_1 r /\
      (?e. !d. coprime(d,&(nproduct Tp I))
               ==> ring_pow r (psi d) (p EXP e) = ring_1 r) /\
      (!d. coprime(d,&(nproduct Tp I))
           ==> ring_divides r lam (ring_sub r (psi d) (ring_1 r))) /\
      ia_tw_free_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_free_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ia_tw_coinv_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_coinv_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ia_tw_qold_hyp qb rb Sg r p N Tp Sp k alg thetabar /\
      ia_tw_qold_hyp qb rb Sg r p (N DIV v0) (Tp DELETE v0) Sp k alg
        thetabar /\
      ml_ia_steinberg_hyp qb rb Sg r p N Tp Sp k alg thetabar v0 lam /\
      ml_ia_psi_rep_hyp qb rb Sg r p N Tp Sp k alg thetabar psi
        (scalar_slices_ring r sv ks xv y)
        (ring_coset (powser_ring r sv)
           (ideal_generated (powser_ring r sv)
              (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
           (poly_mul r (poly_const r (ring_of_num r 4))
              (poly_add r
                 (poly_mul r (poly_var r (y a0 4)) (poly_var r (y a0 4)))
                 (poly_mul r (poly_var r (y a0 5)) (poly_var r (y a0 6))))))
        (\c. ring_coset (powser_ring r sv)
               (ideal_generated (powser_ring r sv)
                  (UNIONS {slice_relations r (xv a) (y a) | a IN ks}))
               (poly_const r c))
        rr v0
      ==> ia_modular_level r (N DIV v0) Sp k alg thetabar`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ML_IA_PATCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[SKOLEM_THM] THEN
  MATCH_MP_TAC(TAUT `(p ==> F) ==> ~p`) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun c -> ASSUME_TAC(GEN `n:num` c))
    (CONJUNCTS(SPEC `n:num` th))) THEN
  MP_TAC(ISPECL [`r:R ring`; `nu:R->num`; `ks:X->bool`; `xv:X->R`;
                 `y:X->num->V`; `sv:V->bool`; `rr:num`]
     ML_IAC_RA83_RINF_SIDE) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ml_ia_hyp_tac "ia2_ca_hyp"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  SUBGOAL_THEN
   `maximal_ideal (r:R ring) {a | a IN ring_carrier r /\ ~ring_unit r a}`
  ASSUME_TAC THENL
   [REWRITE_TAC[MAXIMAL_IDEAL_NONUNITS; GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam:R) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(lam:R) IN vfilt r nu 1` THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `sv:V->bool`; `ks:X->bool`; `xv:X->R`;
                 `y:X->num->V`; `a0:X`] ML_IAC_RA107_DIN) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac []; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(MP (SPEC `lam:R` (CONJUNCT2 th))
                  (ASSUME `(lam:R) IN ring_carrier r`))) THEN
  (* The exponent n0 is read off the assumption "!n. ~(n0 = 0)".             *)
  FIRST_ASSUM(fun th ->
    let l,z = dest_eq(dest_neg(snd(dest_forall(concl th)))) in
    if z = `0` then
      MP_TAC(ISPECL [`r:R ring`; `nu:R->num`; `lam:R`; `ks:X->bool`;
                     `xv:X->R`; `y:X->num->V`; `sv:V->bool`; `a0:X`; l]
        SCALAR_SLICES_DISC_NOT_NILPOTENT)
    else NO_TAC) THEN
  ANTS_TAC THENL [ml_ia_conjs_tac [ASM_SIMP_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE
   [`:R`,`:L`; `:((V->num)->R)->bool`,`:A`; `:mlia_mp`,`:X`]
   ML_IAC_RA70_IA) THEN
  MAP_EVERY EXISTS_TAC
   [`r:R ring`;
    `{a | a IN ring_carrier (r:R ring) /\ ~ring_unit r a}`;
    `{x | x IN ring_carrier (scalar_slices_ring (r:R ring) (sv:V->bool)
                               (ks:X->bool) xv (y:X->num->V)) /\
          ~ring_unit (scalar_slices_ring r sv ks xv y) x}`;
    `rr:num`;
    `\m:num. {q | q IN ring_carrier (powser_ring (r:R ring) {i:num | i < rr})
                  /\
                  !x. x IN group_carrier ((G:num->mlia_mp group) m)
                      ==> (e':num->(((V->num)->R)->bool)->mlia_mp->mlia_mp) m
                            ((hs:num->((num->num)->R)->((V->num)->R)->bool)
                               m q) x =
                          group_id (G m)}`;
    `hs:num->((num->num)->R)->((V->num)->R)->bool`;
    `\m:num. ((G:num->mlia_mp group) m,
              (e':num->(((V->num)->R)->bool)->mlia_mp->mlia_mp) m)`;
    `bs:num->num->mlia_mp`;
    `hp:((num->num)->R)->((V->num)->R)->bool`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN PURE_REWRITE_TAC[FST; SND] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         GEN_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
         FIRST_ASSUM(ACCEPT_TAC o SPEC `0`)]);;


remove_type_abbrev "mlia_ml";;
remove_type_abbrev "mlia_mp";;
remove_type_abbrev "mlia_ar";;
the_interface := ml_q_iahead_saved_interface;;
type_invention_error := ml_q_iahead_saved_tie;;

