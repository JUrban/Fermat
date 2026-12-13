(* ========================================================================= *)
(* Modularity lifting, the primes q other than p: THE psi-QUOTIENT OF THE    *)
(* TAYLOR-WILES MODULE (two lemmas, called L1 and L4 below, and their        *)
(* general form).                                                            *)
(*                                                                           *)
(*   ML_PSI_QUOTIENT_BASIS   L1: the local lemma                             *)
(*                           ra89_m0_basis of FLT/iaavoid.ml with a          *)
(*                           character psi of the set D of diamonds in the   *)
(*                           place of the trivial character                  *)
(*   ML_PSI_QUOTIENT_LAM     L4: a Hecke polynomial maps                     *)
(*                           the trivial-character quotient into lam times   *)
(*                           itself iff it does so on the psi-quotient       *)
(*                           (lam divides every psi(d) - 1)                  *)
(*   ML_PSI_CHAR_BASIS       the general form of L1: the character quotient  *)
(*                           of a module that is free over a group of        *)
(*                           operators is free over the quotient group       *)
(*   ML_PSI_CHAR_LAM         the general form of L4: two character quotients *)
(*                           with characters congruent modulo lam have the   *)
(*                           same reduction modulo lam                       *)
(*                                                                           *)
(* The first section is general. The setting of ML_PSI_CHAR_BASIS: an        *)
(* abelian group Ug acts                                                     *)
(* on a module (G,e) through scalars dm u, trivially on a subgroup H; D0 is  *)
(* a set of representatives of Ug modulo H; every element of G is a unique   *)
(* r-combination of the dm(d0) y, d0 in D0, y in b; D is a subgroup of Ug    *)
(* and psi a multiplicative map on D with values in r that is 1 on D INTER   *)
(* H. Then every element of G modulo the span n of the dm(d) y - psi(d) y,   *)
(* d in D, is a unique r-combination of the classes of the dm(rep0 be) y,    *)
(* rep0 be running over representatives in D0 of Ug modulo H D. The proof    *)
(* follows the proof of the case psi = 1 in FLT/iaavoid.ml (its local        *)
(* lemmas ra88_span_kill, ra88_fiber_fl, ra88_qb_basis, ra89_transfer and    *)
(* ra89_m0_basis) with weights:                                              *)
(*                                                                           *)
(*  (1) Weights. There is wt on Ug with wt(hh * (dv * rep0 be)) = psi dv and *)
(*      wt(hh * (dv * u)) = psi dv * wt u for hh in H, dv in D               *)
(*      (ML_PSI_WEIGHT_UNIQUE, ML_PSI_WEIGHT_EXISTS): psi transported to     *)
(*      every class of Ug modulo H D along its representative.               *)
(*  (2) For d in D the operator dm d permutes the family dm(d0) y along a    *)
(*      bijection of D0 that keeps the classes and multiplies the weights by *)
(*      psi d (ML_PSI_OP_PERM, ML_PSI_PERM).                                 *)
(*  (3) So for a class c1 and b1 in b the weighted coordinate functional     *)
(*      fl x = sum over the d0 of class c1 of (coefficient of x at (d0,b1))  *)
(*      * wt d0 is r-linear with fl(dm(d) x) = psi d * fl x                  *)
(*      (ML_PSI_FIBER_FL), hence it vanishes on n (ML_PSI_SPAN_KILL).        *)
(*  (4) In G/n the class of dm(d0) y is wt d0 times the class of             *)
(*      dm(rep0(class of d0)) y (ML_PSI_SPAN_COSET); with the functionals of *)
(*      (3) these classes form a basis (ML_PSI_QB_BASIS).                    *)
(*                                                                           *)
(* ML_PSI_CHAR_LAM: P maps M/n into lam (M/n) iff P M lies in n + lam M      *)
(* (ML_PSI_QUOTIENT_SMUL_SETMUL), and n1 + lam M = n2 + lam M for the two    *)
(* spans, because a generator of one is a generator of the other plus lam    *)
(* times an element (ML_PSI_SPAN_SHIFT, ML_PSI_SETMUL_SUBSET).               *)
(*                                                                           *)
(* The second section instantiates both at the Taylor-Wiles module           *)
(* cohcarrier_tw_ml with the unit group of Z/L acting by the diamond         *)
(* variables. NEEDS: FLT/ml_q_iacore.ml (the local lemmas of the head        *)
(* of FLT/iaavoid.ml at top level, prefix ML_IAC_), for the general          *)
(* lemmas that are used unchanged: ra80_coset_perm, ra80_coef_select,        *)
(* ra80_sum_smul, ra80_sum_add, ra99_rep_perm_g, ra88_qb_xsum,               *)
(* ra88_qb_exists, ra81_frac_facts, ra79_ml_diam_mul, ra79_ml_diam_triv. No  *)
(* new constant. The file pins the numeral priorities after its needs line   *)
(* and restores the overloading interface at its end.                        *)
(* ========================================================================= *)

let ml_q_psiquot_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_q_iacore.ml";;
type_invention_error := true;;

let ml_q_psiquot_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The conjuncts of a hypothesis become assumptions with the given labels.   *)
let ml_psi_label_conjuncts (ls:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t) (zip ls (CONJUNCTS th));;

(* ========================================================================= *)
(* General lemmas on groups and modules. They cite the general lemmas of the *)
(* head of FLT/iaavoid.ml that FLT/ml_q_iacore.ml has at top level           *)
(* (ML_IAC_RA80_*, ML_IAC_RA88_QB_*, ML_IAC_RA99_REP_PERM_G).                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An additive functional fl on a module (G,e) that takes the same value on  *)
(* dm(d) x and on ps(d) x for all d in D and all x vanishes on the submodule *)
(* spanned by the differences dm(d) x - ps(d) x: the scalars commute, so     *)
(* the multiples of a difference are differences. (The local lemma           *)
(* ra88_span_kill of FLT/iaavoid.ml has "fl(dm(d) x) = fl x and ps(d)        *)
(* acts as the identity" in the place of the last hypothesis.)               *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_SPAN_KILL = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (r:R ring) (fl:B->R) (D:U->bool)
    (dm:U->S) (ps:U->S).
     module Ar (G,e) /\
     (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
     (!d. d IN D ==> dm d IN ring_carrier Ar /\ ps d IN ring_carrier Ar) /\
     (!d x. d IN D /\ x IN group_carrier G
            ==> fl(e (dm d) x) = fl(e (ps d) x))
     ==> !u. u IN module_span Ar (G,e)
                {group_mul G (e (dm d) x) (group_inv G (e (ps d) x)) |
                 d,x | d IN D /\ x IN group_carrier G}
             ==> fl u = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL;
    MODULE_1_SMUL; MODULE_MUL_SMUL] THEN
  SUBGOAL_THEN `fl(group_id(G:B group)) = ring_0(r:R ring)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`group_id(G:B group)`; `group_id(G:B group)`]) THEN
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
   `zs = {x | x IN group_carrier G /\
              !a. a IN ring_carrier Ar
                  ==> fl((e:S->B->B) a x) = ring_0(r:R ring)}` THEN
  SUBGOAL_THEN `submodule (Ar:S ring) (G:B group,e:S->B->B) zs`
  ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_NEG_0; RING_ADD_LZERO;
                 RING_0] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (Ar:S ring) a' a`) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d x a. d IN (D:U->bool) /\ x IN group_carrier G /\ a IN ring_carrier Ar
            ==> fl((e:S->B->B) a (group_mul G (e ((dm:U->S) d) x)
                     (group_inv G (e ((ps:U->S) d) x)))) = ring_0(r:R ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(dm:U->S) d IN ring_carrier Ar /\ (ps:U->S) d IN ring_carrier Ar /\
      (e:S->B->B) a x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:S->B->B) a (e ((dm:U->S) d) x) = e (dm d) (e a x) /\
      e a (e ((ps:U->S) d) x) = e (ps d) (e a x)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC RING_ADD_RNEG THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`;
   `{group_mul G ((e:S->B->B) ((dm:U->S) d) x)
       (group_inv G (e ((ps:U->S) d) x)) |
     d,x | d IN (D:U->bool) /\ x IN group_carrier G}`; `zs:B->bool`]
   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "zs" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `u:B`) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(Ar:S ring)`) THEN
  ASM_SIMP_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The weighted coordinate functional of a fibre. Let every x of (G,e) be a  *)
(* unique r-combination of the w(d0,y), (d0,y) in D0 CROSS b, let cl be a    *)
(* labelling of D0 and wt a weight on D0 with values in r. For a label c1    *)
(* and b1 in b the functional                                                *)
(*     fl x = sum over the d0 with cl d0 = c1 of (coefficient of x at        *)
(*            (d0,b1)) * wt d0                                               *)
(* is r-linear, and when the scalar dm(d) permutes the w(d0,y) along a       *)
(* bijection sg of D0 that keeps the labels and multiplies the weights by    *)
(* ps(d), then fl(dm(d) x) = ps(d) * fl x. (The local lemma ra88_fiber_fl of *)
(* FLT/iaavoid.ml is the case of the weight 1, without the linearity.)       *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_FIBER_FL = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (dm:U->S)
    (D0:U->bool) (b:B->bool) (w:U#B->B) (D:U->bool) (cl:U->L) (wt:U->R)
    (ps:U->R) c1 b1.
     module Ar (G,e) /\ ring_homomorphism (r,Ar) sc /\
     FINITE D0 /\ FINITE b /\ b1 IN b /\
     (!z. z IN D0 CROSS b ==> w z IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (D0 CROSS b) c /\
                   (!z. z IN D0 CROSS b ==> c z IN ring_carrier r) /\
                   x = group_sum G (D0 CROSS b) (\z. e (sc (c z)) (w z))) /\
     (!d0. d0 IN D0 ==> wt d0 IN ring_carrier r) /\
     (!d. d IN D
          ==> dm d IN ring_carrier Ar /\ ps d IN ring_carrier r /\
              ?sg. (!d0. d0 IN D0
                         ==> sg d0 IN D0 /\ cl (sg d0) = cl d0 /\
                             wt (sg d0) = ring_mul r (ps d) (wt d0)) /\
                   (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                             ==> d0 = d0') /\
                   (!d0 y. d0 IN D0 /\ y IN b
                           ==> e (dm d) (w(d0,y)) = w(sg d0,y)))
     ==> ?fl. (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
              (!x y. x IN group_carrier G /\ y IN group_carrier G
                     ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
              (!a x. a IN ring_carrier r /\ x IN group_carrier G
                     ==> fl(e (sc a) x) = ring_mul r a (fl x)) /\
              (!d x. d IN D /\ x IN group_carrier G
                     ==> fl(e (dm d) x) = ring_mul r (ps d) (fl x)) /\
              (!a d0 y. a IN ring_carrier r /\ d0 IN D0 /\ y IN b
                        ==> fl(e (sc a) (w(d0,y))) =
                            if cl d0 = c1 /\ y = b1
                            then ring_mul r a (wt d0) else ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP t th)))
   [MODULE_SMUL; MODULE_1_SMUL; MODULE_0_SMUL] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (sc:R->S) c IN ring_carrier Ar) /\
    sc (ring_0 r) = ring_0 Ar /\ sc (ring_1 r) = ring_1 Ar`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:R ring,Ar:S ring) (sc:R->S)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
                 `(D0:U->bool) CROSS (b:B->bool)`; `w:U#B->B`]
    ML_IAC_RA80_COEF_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CO:B->U#B->R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x d0. x IN group_carrier G /\ d0 IN D0
           ==> (CO:B->U#B->R) x (d0,(b1:B)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_CROSS]; ALL_TAC] THEN
  EXISTS_TAC
   `\x:B. ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
            (\d0. ring_mul r ((CO:B->U#B->R) x (d0,(b1:B)))
                             ((wt:U->R) d0))` THEN
  BETA_TAC THEN REWRITE_TAC[RING_SUM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(CO:B->U#B->R) (group_mul G x y) =
      RESTRICTION ((D0:U->bool) CROSS (b:B->bool))
       (\z. ring_add (r:R ring) (CO x z) (CO y z))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION; RING_ADD] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (G:B group) ((D0:U->bool) CROSS (b:B->bool))
         (\z. (e:S->B->B) ((sc:R->S)
                (ring_add (r:R ring) ((CO:B->U#B->R) x z) (CO y z)))
              ((w:U#B->B) z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                     `sc:R->S`; `(D0:U->bool) CROSS (b:B->bool)`;
                     `w:U#B->B`; `(CO:B->U#B->R) x`; `(CO:B->U#B->R) y`]
        ML_IAC_RA80_SUM_ADD) THEN
      ASM_SIMP_TAC[FINITE_CROSS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
       (\d0. ring_add r
              (ring_mul r ((CO:B->U#B->R) x (d0,(b1:B))) ((wt:U->R) d0))
              (ring_mul r (CO y (d0,b1)) (wt d0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM; RING_ADD_RDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN
      ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT; RING_MUL]];
    MAP_EVERY X_GEN_TAC [`a:R`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(CO:B->U#B->R) ((e:S->B->B) ((sc:R->S) a) x) =
      RESTRICTION ((D0:U->bool) CROSS (b:B->bool))
       (\z. ring_mul (r:R ring) a (CO x z))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION; RING_MUL] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (G:B group) ((D0:U->bool) CROSS (b:B->bool))
         (\z. (e:S->B->B) ((sc:R->S) ((CO:B->U#B->R) x z))
                (e (sc (a:R)) ((w:U#B->B) z)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:U#B` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(CO:B->U#B->R) x z IN ring_carrier r /\
          (w:U#B->B) z IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(sc:R->S) (ring_mul r a ((CO:B->U#B->R) x z)) =
          ring_mul Ar (sc (CO x z)) (sc a)`
        SUBST1_TAC THENL
         [SUBGOAL_THEN
           `ring_mul r (a:R) ((CO:B->U#B->R) x z) = ring_mul r (CO x z) a`
          SUBST1_TAC THENL
           [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                       `sc:R->S`; `(D0:U->bool) CROSS (b:B->bool)`;
                       `w:U#B->B`; `(CO:B->U#B->R) x`; `(sc:R->S) a`]
          ML_IAC_RA80_SUM_SMUL) THEN
        ASM_SIMP_TAC[FINITE_CROSS]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
       (\d0. ring_mul r a
              (ring_mul r ((CO:B->U#B->R) x (d0,(b1:B))) ((wt:U->R) d0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM; RING_MUL_ASSOC];
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT; RING_MUL]];
    MAP_EVERY X_GEN_TAC [`d:U`; `x:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(d:U) IN D`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `sg:U->U` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`D0:U->bool`; `sg:U->U`] SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `ti:U->U`) THEN
    SUBGOAL_THEN `!d0. d0 IN D0 ==> (ti:U->U) (sg d0) = d0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                   `sc:R->S`; `D0:U->bool`; `b:B->bool`; `w:U#B->B`;
                   `(dm:U->S) d`; `sg:U->U`; `ti:U->U`; `(CO:B->U#B->R) x`]
      ML_IAC_RA99_REP_PERM_G) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `(CO:B->U#B->R) ((e:S->B->B) ((dm:U->S) d) x) =
      RESTRICTION ((D0:U->bool) CROSS (b:B->bool))
       (\z. CO x ((ti:U->U) (FST z),SND z))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   IN_CROSS; FORALL_PAIR_THM] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
       (\d0. ring_mul r ((CO:B->U#B->R) x ((ti:U->U) d0,(b1:B)))
                        ((wt:U->R) d0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; IN_CROSS; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring)
       (IMAGE (sg:U->U) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1})
       (\d0. ring_mul r ((CO:B->U#B->R) x ((ti:U->U) d0,(b1:B)))
                        ((wt:U->R) d0))` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
       (\d0. ring_mul r ((ps:U->R) d)
              (ring_mul r ((CO:B->U#B->R) x (d0,(b1:B))) ((wt:U->R) d0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d0:U` THEN
      REWRITE_TAC[o_DEF; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(ti:U->U) ((sg:U->U) d0) = d0 /\
        (wt:U->R) (sg d0) = ring_mul r ((ps:U->R) d) (wt d0)`
       (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(last(CONJUNCTS(ISPEC `r:R ring` RING_MUL_AC))) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT; RING_MUL]];
    MAP_EVERY X_GEN_TAC [`a:R`; `d1:U`; `y1:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(CO:B->U#B->R) ((e:S->B->B) ((sc:R->S) a) ((w:U#B->B)(d1,y1))) =
      RESTRICTION ((D0:U->bool) CROSS (b:B->bool))
       (\z. if z = (d1,y1) then a else ring_0 (r:R ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_CROSS];
        REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
        TRANS_TAC EQ_TRANS
         `group_sum (G:B group) ((D0:U->bool) CROSS (b:B->bool))
           (\z. if z = ((d1:U),(y1:B))
                then (e:S->B->B) ((sc:R->S) a) ((w:U#B->B) z)
                else group_id G)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:U#B` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[IN_CROSS];
          MATCH_MP_TAC GROUP_SUM_EQ_DELTA THEN ASM_SIMP_TAC[IN_CROSS]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(y1:B) = b1` THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (r:R ring) {d0:U | d0 IN D0 /\ (cl:U->L) d0 = c1}
         (\d0. if d0 = d1 then ring_mul r a ((wt:U->R) d1)
               else ring_0 r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d0:U` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; IN_CROSS; PAIR_EQ] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[RESTRICTION; IN_CROSS; PAIR_EQ; IN_ELIM_THM;
                   RING_MUL_LZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* A basis of a quotient from a basis with weights. Let the w z, z in s,     *)
(* generate the r-module (G,er), let pq map it onto (G0,e0), let cl label s  *)
(* by Ek with representatives rep k, and let every w z become the multiple   *)
(* wt z of w(rep(cl z)) in G0, with wt(rep k) = 1. If there are additive     *)
(* functionals fl k, k in Ek, that vanish on the kernel of pq and take the   *)
(* value a * wt z or 0 on a w z according as cl z = k or not, then every     *)
(* element of G0 is a unique combination of the pq(w(rep k)). (The local     *)
(* lemma ra88_qb_basis of FLT/iaavoid.ml is the case wt = 1.)                *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_QB_BASIS = prove
 (`!(r:R ring) (G:B group) (er:R->B->B) (G0:C group) (e0:R->C->C) (pq:B->C)
    (s:K->bool) (w:K->B) (Ek:L->bool) (cl:K->L) (rep:L->K) (fl:L->B->R)
    (wt:K->R).
     module r (G,er) /\ module r (G0,e0) /\
     module_homomorphism r ((G,er),(G0,e0)) pq /\
     IMAGE pq (group_carrier G) = group_carrier G0 /\
     FINITE s /\ FINITE Ek /\ (!z. z IN s ==> w z IN group_carrier G) /\
     (!x. x IN group_carrier G
          ==> ?c. (!z. z IN s ==> c z IN ring_carrier r) /\
                  x = group_sum G s (\z. er (c z) (w z))) /\
     (!z. z IN s ==> cl z IN Ek /\ wt z IN ring_carrier r) /\
     (!k. k IN Ek
          ==> rep k IN s /\ cl (rep k) = k /\ wt (rep k) = ring_1 r) /\
     (!z. z IN s ==> pq (w z) = e0 (wt z) (pq (w (rep (cl z))))) /\
     (!k x. k IN Ek /\ x IN group_carrier G ==> fl k x IN ring_carrier r) /\
     (!k x y. k IN Ek /\ x IN group_carrier G /\ y IN group_carrier G
              ==> fl k (group_mul G x y) = ring_add r (fl k x) (fl k y)) /\
     (!k a z. k IN Ek /\ a IN ring_carrier r /\ z IN s
              ==> fl k (er a (w z)) =
                  if cl z = k then ring_mul r a (wt z) else ring_0 r) /\
     (!k x. k IN Ek /\ x IN group_carrier G /\ pq x = group_id G0
            ==> fl k x = ring_0 r)
     ==> !x. x IN group_carrier G0
             ==> ?!c. EXTENSIONAL Ek c /\
                      (!k. k IN Ek ==> c k IN ring_carrier r) /\
                      x = group_sum G0 Ek (\k. e0 (c k) (pq (w (rep k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["mG"; "mG0"; "hom"; "onto"; "fs"; "fE"; "wG"; "gen"; "clwt"; "rep";
    "tr"; "flc"; "fla"; "flv"; "flk"]) THEN
  REMOVE_THEN "tr" (LABEL_TAC "tr" o GSYM) THEN
  SUBGOAL_THEN `abelian_group (G:B group) /\ abelian_group (G0:C group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "mG" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
      USE_THEN "mG0" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP)];
    ALL_TAC] THEN
  USE_THEN "mG" (ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "hom" (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "homs") o
    REWRITE_RULE[module_homomorphism]) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G ==> (pq:B->C) x IN group_carrier G0`
  (LABEL_TAC "pqG") THENL
   [USE_THEN "onto" (SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:L->R.
      (!k. k IN Ek ==> c k IN ring_carrier r)
      ==> group_sum G Ek (\k. (er:R->B->B) (c k) ((w:K->B) ((rep:L->K) k)))
          IN group_carrier G /\
          (pq:B->C) (group_sum G Ek (\k. er (c k) (w (rep k)))) =
          group_sum G0 Ek (\k. (e0:R->C->C) (c k) (pq (w (rep k)))) /\
          (!k'. k' IN Ek
                ==> (fl:L->B->R) k'
                      (group_sum G Ek (\k. er (c k) (w (rep k)))) = c k')`
  (LABEL_TAC "xs") THENL
   [X_GEN_TAC `c:L->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `G:B group`; `er:R->B->B`; `G0:C group`;
      `e0:R->C->C`; `pq:B->C`; `Ek:L->bool`; `\k. (w:K->B) ((rep:L->K) k)`;
      `fl:L->B->R`; `c:L->R`] ML_IAC_RA88_QB_XSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:L` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x:C) IN group_carrier G0` THEN
    USE_THEN "onto" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "gen" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cy:K->R`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`r:R ring`; `G0:C group`; `e0:R->C->C`; `s:K->bool`;
                   `Ek:L->bool`; `cl:K->L`;
                   `\k. (pq:B->C) ((w:K->B) ((rep:L->K) k))`;
                   `\z. ring_mul r ((cy:K->R) z) ((wt:K->R) z)`]
      ML_IAC_RA88_QB_EXISTS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `k:L` THEN DISCH_TAC THEN
        USE_THEN "pqG" MATCH_MP_TAC THEN USE_THEN "wG" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `z:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c':L->R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `G0:C group`; `pq:B->C`; `s:K->bool`;
                   `\z. (er:R->B->B) ((cy:K->R) z) ((w:K->B) z)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(cy:K->R) z IN ring_carrier r /\ (wt:K->R) z IN ring_carrier r /\
      (w:K->B) z IN group_carrier G /\
      (pq:B->C) (w ((rep:L->K) ((cl:K->L) z))) IN group_carrier G0`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "pqG" MATCH_MP_TAC THEN
      USE_THEN "wG" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(e0:R->C->C) ((cy:K->R) z) ((pq:B->C) ((w:K->B) z))` THEN
    CONJ_TAC THENL
     [USE_THEN "homs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC `z:K`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "mG0" (MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:L->R`; `c2:L->R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x1")))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "x2")))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IN] EXTENSIONAL_EQ) THEN
  EXISTS_TAC `Ek:L->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `k:L` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(k:L) IN Ek` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  USE_THEN "xs" (MP_TAC o SPEC `c2:L->R`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "xs" (MP_TAC o SPEC `c1:L->R`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "x1" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "x2" (SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `xs1 = group_sum G Ek
            (\k. (er:R->B->B) ((c1:L->R) k) ((w:K->B) ((rep:L->K) k)))` THEN
  ABBREV_TAC
   `xs2 = group_sum G Ek
            (\k. (er:R->B->B) ((c2:L->R) k) ((w:K->B) ((rep:L->K) k)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "f1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "f2"))) THEN
  SUBGOAL_THEN
   `(fl:L->B->R) k (group_mul G xs1 (group_inv G xs2)) = ring_0 r`
  ASSUME_TAC THENL
   [USE_THEN "flk" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fl:L->B->R) k xs1 =
    ring_add r (fl k (group_mul G xs1 (group_inv G xs2))) (fl k xs2)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `xs1:B = group_mul G (group_mul G xs1 (group_inv G xs2)) xs2`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "fla" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fl:L->B->R) k xs1 = c1 k /\ fl k xs2 = c2 k`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [USE_THEN "f1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "f2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_ADD_LZERO THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Weights on the classes of a group modulo H D. In an abelian group Ug let  *)
(* H and D be subgroups and psi a map on D with values in a ring r that is   *)
(* multiplicative and is 1 on D INTER H. Then psi dv depends only on the     *)
(* product hh * (dv * rho), hh in H (ML_PSI_WEIGHT_UNIQUE; no commutativity  *)
(* is used). Before it an exchange law for products of five elements of an   *)
(* abelian group, used for the weights (ML_PSI_ABELIAN_MUL_SWAP).            *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_ABELIAN_MUL_SWAP = prove
 (`!(G:A group) a b c d x.
     abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
     c IN group_carrier G /\ d IN group_carrier G /\ x IN group_carrier G
     ==> group_mul G a (group_mul G b (group_mul G c (group_mul G d x))) =
         group_mul G (group_mul G a c) (group_mul G (group_mul G b d) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let ML_PSI_WEIGHT_UNIQUE = prove
 (`!(Ug:U group) (H:U->bool) (D:U->bool) (r:R ring) (psi:U->R)
    rho hh hh' dv dv'.
     H subgroup_of Ug /\ D subgroup_of Ug /\
     (!d. d IN D ==> psi d IN ring_carrier r) /\
     (!d d'. d IN D /\ d' IN D
             ==> psi (group_mul Ug d d') = ring_mul r (psi d) (psi d')) /\
     (!d. d IN D /\ d IN H ==> psi d = ring_1 r) /\
     rho IN group_carrier Ug /\ hh IN H /\ hh' IN H /\ dv IN D /\ dv' IN D /\
     group_mul Ug hh (group_mul Ug dv rho) =
     group_mul Ug hh' (group_mul Ug dv' rho)
     ==> psi dv = psi dv'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["hH"; "hD"; "pc"; "mult"; "ker"; "rc"; "h1"; "h2"; "d1"; "d2"; "eq"]) THEN
  SUBGOAL_THEN
   `hh IN group_carrier (Ug:U group) /\ hh' IN group_carrier Ug /\
    dv IN group_carrier Ug /\ dv' IN group_carrier Ug`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `tq:U = group_mul Ug dv (group_inv Ug dv')` THEN
  SUBGOAL_THEN `(tq:U) IN D /\ tq IN H` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "tq" THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `tq:U = group_mul Ug (group_inv Ug hh) hh'`
      SUBST1_TAC THENL
       [EXPAND_TAC "tq" THEN USE_THEN "eq" MP_TAC THEN GROUP_TAC;
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `dv:U = group_mul Ug tq dv'` SUBST1_TAC THENL
   [EXPAND_TAC "tq" THEN GROUP_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul r ((psi:U->R) tq) (psi dv')` THEN
  CONJ_TAC THENL
   [USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:U->R) tq = ring_1 r` SUBST1_TAC THENL
   [USE_THEN "ker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_LID THEN
  USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the weights. With the hypotheses of ML_PSI_WEIGHT_UNIQUE in  *)
(* an abelian group, let cl0 label the classes modulo H D by Ecl, with a     *)
(* representative rep0 be of every class be. Then there is a function wt on  *)
(* the group with values in r such that wt(hh * (dv * rep0 be)) = psi dv,    *)
(* and so wt(hh * (dv * u)) = psi dv * wt u (hh in H, dv in D): wt is psi    *)
(* transported to every class along its representative.                      *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_WEIGHT_EXISTS = prove
 (`!(Ug:U group) (H:U->bool) (D:U->bool) (r:R ring) (psi:U->R)
    (Ecl:L->bool) (cl0:U->L) (rep0:L->U).
     abelian_group Ug /\ H subgroup_of Ug /\ D subgroup_of Ug /\
     (!d. d IN D ==> psi d IN ring_carrier r) /\
     (!d d'. d IN D /\ d' IN D
             ==> psi (group_mul Ug d d') = ring_mul r (psi d) (psi d')) /\
     (!d. d IN D /\ d IN H ==> psi d = ring_1 r) /\
     (!u. u IN group_carrier Ug ==> cl0 u IN Ecl) /\
     (!u u'. u IN group_carrier Ug /\ u' IN group_carrier Ug
             ==> (cl0 u = cl0 u' <=>
                  ?hh dv. hh IN H /\ dv IN D /\
                          u = group_mul Ug hh (group_mul Ug dv u'))) /\
     (!be. be IN Ecl ==> rep0 be IN group_carrier Ug /\ cl0 (rep0 be) = be)
     ==> ?wt. (!u. u IN group_carrier Ug ==> wt u IN ring_carrier r) /\
              (!be hh dv.
                 be IN Ecl /\ hh IN H /\ dv IN D
                 ==> wt (group_mul Ug hh (group_mul Ug dv (rep0 be))) =
                     psi dv) /\
              (!u hh dv.
                 u IN group_carrier Ug /\ hh IN H /\ dv IN D
                 ==> wt (group_mul Ug hh (group_mul Ug dv u)) =
                     ring_mul r (psi dv) (wt u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["ab"; "hH"; "hD"; "pc"; "mult"; "ker"; "clE"; "cliff"; "rep"]) THEN
  SUBGOAL_THEN
   `(!x:U. x IN H ==> x IN group_carrier Ug) /\
    (!x:U. x IN D ==> x IN group_carrier Ug)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hH" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "hD" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:U. u IN group_carrier Ug
          ==> (rep0:L->U) ((cl0:U->L) u) IN group_carrier Ug /\
              cl0 (rep0 (cl0 u)) = cl0 u`
  (LABEL_TAC "rc") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "rep" MATCH_MP_TAC THEN
    USE_THEN "clE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:U. u IN group_carrier Ug
          ==> ?hh dv. hh IN H /\ dv IN D /\
                      u = group_mul Ug hh
                           (group_mul Ug dv ((rep0:L->U) ((cl0:U->L) u)))`
  (LABEL_TAC "dec") THENL
   [X_GEN_TAC `u:U` THEN DISCH_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `u:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "cliff"
     (MP_TAC o SPECL [`u:U`; `(rep0:L->U) ((cl0:U->L) u)`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `wt = \u:U. (psi:U->R)
            (@dv. dv IN D /\
                  ?hh. hh IN H /\
                       u = group_mul Ug hh
                            (group_mul Ug dv
                              ((rep0:L->U) ((cl0:U->L) u))))` THEN
  SUBGOAL_THEN
   `!u hh dv. u IN group_carrier Ug /\ hh IN H /\ dv IN D /\
              u = group_mul Ug hh
                   (group_mul Ug dv ((rep0:L->U) ((cl0:U->L) u)))
              ==> (wt:U->R) u = psi dv`
  (LABEL_TAC "wdef") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ueq")))) THEN
    EXPAND_TAC "wt" THEN
    MP_TAC(ISPEC
     `\dv:U. dv IN D /\
             ?hh. hh IN H /\
                  (u:U) = group_mul Ug hh
                           (group_mul Ug dv
                             ((rep0:L->U) ((cl0:U->L) u)))`
     SELECT_AX) THEN
    DISCH_THEN(MP_TAC o SPEC `dv:U`) THEN BETA_TAC THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `hh:U` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "ueq" ACCEPT_TAC];
      ALL_TAC] THEN
    ABBREV_TAC
     `dv1:U = @dv. dv IN D /\
                   ?hh. hh IN H /\
                        (u:U) = group_mul Ug hh
                                 (group_mul Ug dv
                                   ((rep0:L->U) ((cl0:U->L) u)))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `hh1:U`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ueq1")))) THEN
    MATCH_MP_TAC ML_PSI_WEIGHT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`Ug:U group`; `H:U->bool`; `D:U->bool`; `r:R ring`;
      `(rep0:L->U) ((cl0:U->L) u)`; `hh1:U`; `hh:U`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SIMP_TAC[];
      USE_THEN "ueq1" (SUBST1_TAC o SYM) THEN USE_THEN "ueq" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!be hh dv.
      be IN Ecl /\ hh IN H /\ dv IN D
      ==> (wt:U->R) (group_mul Ug hh (group_mul Ug dv ((rep0:L->U) be))) =
          psi dv`
  (LABEL_TAC "w2") THENL
   [MAP_EVERY X_GEN_TAC [`be:L`; `hh:U`; `dv:U`] THEN STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `be:L`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_mul Ug hh (group_mul Ug dv ((rep0:L->U) be)) IN group_carrier Ug`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ABBREV_TAC
     `u:U = group_mul Ug hh (group_mul Ug dv ((rep0:L->U) be))` THEN
    SUBGOAL_THEN `(cl0:U->L) u = be` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(cl0:U->L) ((rep0:L->U) be)` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      USE_THEN "cliff" (MP_TAC o SPECL [`u:U`; `(rep0:L->U) be`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MAP_EVERY EXISTS_TAC [`hh:U`; `dv:U`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "wdef" MATCH_MP_TAC THEN EXISTS_TAC `hh:U` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `wt:U->R` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:U` THEN DISCH_TAC THEN
    USE_THEN "dec" (MP_TAC o SPEC `u:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hh:U` (X_CHOOSE_THEN `dv:U`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ueq"))))) THEN
    SUBGOAL_THEN `(wt:U->R) u = psi (dv:U)` SUBST1_TAC THENL
     [USE_THEN "wdef" MATCH_MP_TAC THEN EXISTS_TAC `hh:U` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "w2" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`u:U`; `hh:U`; `d:U`] THEN STRIP_TAC THEN
    USE_THEN "dec" (MP_TAC o SPEC `u:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h1:U` (X_CHOOSE_THEN `dv1:U`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ueq"))))) THEN
    USE_THEN "rc" (MP_TAC o SPEC `u:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(h1:U) IN group_carrier Ug /\ (dv1:U) IN group_carrier Ug /\
      (hh:U) IN group_carrier Ug /\ (d:U) IN group_carrier Ug`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(wt:U->R) u = psi (dv1:U)` SUBST1_TAC THENL
     [USE_THEN "wdef" MATCH_MP_TAC THEN EXISTS_TAC `h1:U` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul Ug hh (group_mul Ug d u):U =
      group_mul Ug (group_mul Ug hh h1)
       (group_mul Ug (group_mul Ug d dv1) ((rep0:L->U) ((cl0:U->L) u)))`
    SUBST1_TAC THENL
     [USE_THEN "ueq" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
      MATCH_MP_TAC ML_PSI_ABELIAN_MUL_SWAP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(psi:U->R) (group_mul Ug d dv1)` THEN CONJ_TAC THENL
     [USE_THEN "w2" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "clE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
      USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A group of operators on a module. Let dm map an abelian group Ug into the *)
(* scalars of (G,e) multiplicatively on G (dm(u) dm(u') x = dm(u u') x) and  *)
(* let dm(h) act as the identity for h in the subgroup H. If d0 * d and s    *)
(* differ by an element of H, then dm(d) dm(d0) y = dm(s) y. (The local      *)
(* lemma ra80_free_perm of FLT/iaavoid.ml, there for the diamond             *)
(* operators of a Hecke module.)                                             *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_OP_PERM = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (Ug:U group) (H:U->bool) (dm:U->S)
    d d0 s y.
     module Ar (G,e) /\ abelian_group Ug /\ H subgroup_of Ug /\
     (!u. u IN group_carrier Ug ==> dm u IN ring_carrier Ar) /\
     (!u u' x. u IN group_carrier Ug /\ u' IN group_carrier Ug /\
               x IN group_carrier G
               ==> e (dm u) (e (dm u') x) = e (dm (group_mul Ug u u')) x) /\
     (!h x. h IN H /\ x IN group_carrier G ==> e (dm h) x = x) /\
     d IN group_carrier Ug /\ d0 IN group_carrier Ug /\
     s IN group_carrier Ug /\
     group_mul Ug (group_mul Ug d0 d) (group_inv Ug s) IN H /\
     y IN group_carrier G
     ==> e (dm d) (e (dm d0) y) = e (dm s) y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["mod"; "ab"; "hH"; "dmc"; "dmm"; "dmt"; "dc"; "d0c"; "sc"; "hin";
    "yc"]) THEN
  ABBREV_TAC `h:U = group_mul Ug (group_mul Ug d0 d) (group_inv Ug s)` THEN
  SUBGOAL_THEN `(h:U) IN group_carrier Ug` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul Ug h s:U = group_mul Ug d d0` (LABEL_TAC "hs") THENL
   [EXPAND_TAC "h" THEN
    TRANS_TAC EQ_TRANS `group_mul Ug d0 d:U` THEN CONJ_TAC THENL
     [GROUP_TAC;
      USE_THEN "ab" (MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(e:S->B->B) ((dm:U->S) (group_mul Ug d d0)) y` THEN
  CONJ_TAC THENL
   [USE_THEN "dmm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hs" (SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS `(e:S->B->B) ((dm:U->S) h) (e (dm (s:U)) y)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "dmm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "dmt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient map of a module in one statement, in the form used below:    *)
(* the quotient by a submodule n is a module, right_coset G n maps G onto    *)
(* it, is additive, commutes with the scalars, and sends exactly n to the    *)
(* neutral element (from MODULE_QUOTIENT_MODULE and                          *)
(* MODULE_EPIMORPHISM_RIGHT_COSET). The next lemma: modulo the span of the   *)
(* differences dm(d) y - ps(d) y, the elements dm(dv) x and ps(dv) x are     *)
(* equal.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_QUOTIENT_MAP = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) n.
     module Ar (G,e) /\ submodule Ar (G,e) n
     ==> module Ar (quotient_module (G,e) n) /\
         IMAGE (right_coset G n) (group_carrier G) =
         group_carrier(FST(quotient_module (G,e) n)) /\
         group_homomorphism (G,FST(quotient_module (G,e) n))
                            (right_coset G n) /\
         (!a x. a IN ring_carrier Ar /\ x IN group_carrier G
                ==> right_coset G n (e a x) =
                    SND(quotient_module (G,e) n) a (right_coset G n x)) /\
         (!x. x IN group_carrier G
              ==> (right_coset G n x =
                   group_id(FST(quotient_module (G,e) n)) <=> x IN n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
                  FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[quotient_module; FST; QUOTIENT_GROUP_ID;
                 RIGHT_COSET_EQ_SUBGROUP]]);;

let ML_PSI_SPAN_COSET = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (D:U->bool) (dm:U->S) (ps:U->S)
    dv x.
     module Ar (G,e) /\ dm dv IN ring_carrier Ar /\
     ps dv IN ring_carrier Ar /\ dv IN D /\ x IN group_carrier G
     ==> right_coset G
          (module_span Ar (G,e)
            {group_mul G (e (dm d) y) (group_inv G (e (ps d) y)) |
             d,y | d IN D /\ y IN group_carrier G})
          (e (dm dv) x) =
         right_coset G
          (module_span Ar (G,e)
            {group_mul G (e (dm d) y) (group_inv G (e (ps d) y)) |
             d,y | d IN D /\ y IN group_carrier G})
          (e (ps dv) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `(e:S->B->B) ((dm:U->S) dv) x IN group_carrier G /\
    e ((ps:U->S) dv) x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ISPECL
     [`Ar:S ring`; `G:B group`; `e:S->B->B`] SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
  REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`dv:U`; `x:B`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The permutation of the representatives made by an element d of D: it      *)
(* keeps the classes modulo H D, multiplies the weights of                   *)
(* ML_PSI_WEIGHT_EXISTS by psi d, and it is the action of the operator dm d  *)
(* on the translates dm(d0) y. (ML_IAC_RA80_COSET_PERM, the lemma            *)
(* ra80_coset_perm, and ML_PSI_OP_PERM put together.)                        *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_PERM = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (r:R ring) (Ug:U group)
    (H:U->bool) (dm:U->S) (D0:U->bool) (D:U->bool) (psi:U->R)
    (cl0:U->L) (wt:U->R) d.
     module Ar (G,e) /\ abelian_group Ug /\ H subgroup_of Ug /\
     (!x. x IN D ==> x IN group_carrier Ug) /\
     (!u. u IN group_carrier Ug ==> dm u IN ring_carrier Ar) /\
     (!u u' x. u IN group_carrier Ug /\ u' IN group_carrier Ug /\
               x IN group_carrier G
               ==> e (dm u) (e (dm u') x) = e (dm (group_mul Ug u u')) x) /\
     (!h x. h IN H /\ x IN group_carrier G ==> e (dm h) x = x) /\
     (!x. x IN D0 ==> x IN group_carrier Ug) /\
     (!u. u IN group_carrier Ug
          ==> ?!d0. d0 IN D0 /\ group_mul Ug u (group_inv Ug d0) IN H) /\
     (!u u'. u IN group_carrier Ug /\ u' IN group_carrier Ug
             ==> (cl0 u = cl0 u' <=>
                  ?hh dv. hh IN H /\ dv IN D /\
                          u = group_mul Ug hh (group_mul Ug dv u'))) /\
     (!u hh dv. u IN group_carrier Ug /\ hh IN H /\ dv IN D
                ==> wt (group_mul Ug hh (group_mul Ug dv u)) =
                    ring_mul r (psi dv) (wt u)) /\
     d IN D
     ==> ?sg. (!d0. d0 IN D0
                    ==> sg d0 IN D0 /\ cl0 (sg d0) = cl0 d0 /\
                        wt (sg d0) = ring_mul r (psi d) (wt d0)) /\
              (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                        ==> d0 = d0') /\
              (!d0 y. d0 IN D0 /\ y IN group_carrier G
                      ==> e (dm d) (e (dm d0) y) = e (dm (sg d0)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["mod"; "ab"; "hH"; "DU"; "dmc"; "dmm"; "dmt"; "D0U"; "D0r"; "cliff";
    "w3"; "dD"]) THEN
  SUBGOAL_THEN `(d:U) IN group_carrier Ug` ASSUME_TAC THENL
   [USE_THEN "DU" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ug:U group`; `H:U->bool`; `D0:U->bool`; `d:U`]
    ML_IAC_RA80_COSET_PERM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sg:U->U` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `d0:U` THEN DISCH_TAC THEN
    USE_THEN "sg" (MP_TAC o SPEC `d0:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(d0:U) IN group_carrier Ug /\ (sg:U->U) d0 IN group_carrier Ug`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?hh:U. hh IN H /\
             (sg:U->U) d0 = group_mul Ug hh (group_mul Ug d d0)`
    (X_CHOOSE_THEN `hh:U` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgeq")))
    THENL
     [EXISTS_TAC
       `group_inv Ug (group_mul Ug (group_mul Ug d0 d)
                                   (group_inv Ug ((sg:U->U) d0))):U` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `group_mul Ug d d0:U = group_mul Ug d0 d`
        SUBST1_TAC THENL
         [USE_THEN "ab"
           (MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
          ASM_REWRITE_TAC[];
          GROUP_TAC]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cliff" (MP_TAC o SPECL [`(sg:U->U) d0`; `d0:U`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MAP_EVERY EXISTS_TAC [`hh:U`; `d:U`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sgeq" SUBST1_TAC THEN USE_THEN "w3" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`d0:U`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sg" (MP_TAC o SPEC `d0:U`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(d0:U) IN group_carrier Ug /\ (sg:U->U) d0 IN group_carrier Ug`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ML_PSI_OP_PERM THEN
    MAP_EVERY EXISTS_TAC
     [`Ar:S ring`; `G:B group`; `Ug:U group`; `H:U->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE CHARACTER QUOTIENT OF A MODULE THAT IS FREE OVER A GROUP OF           *)
(* OPERATORS (the general form of L1). Let an                                *)
(* abelian group Ug act on the module (G,e) through scalars dm u, trivially  *)
(* on the subgroup H, let D0 be a set of representatives of Ug modulo H, and *)
(* let every x in G be a unique r-combination (scalars along sc) of the      *)
(* dm(d0) y, d0 in D0, y in b: G is free over the group ring of Ug/H with    *)
(* basis b. Let D be a subgroup of Ug and psi a multiplicative map on D with *)
(* values in r that is 1 on D INTER H. Let n be the span of the differences  *)
(* dm(d) y - psi(d) y, d in D. Then, with rep0 a choice of representatives   *)
(* in D0 of the classes of Ug modulo H D, every element of G/n is a unique   *)
(* r-combination of the classes of the dm(rep0 be) y, be in Ecl, y in b:     *)
(* G/n is free over the group ring of Ug/(H D) with basis b.                 *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_CHAR_BASIS = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (r:R ring) (sc:R->S) (Ug:U group)
    (H:U->bool) (dm:U->S) (D0:U->bool) (b:B->bool) (D:U->bool) (psi:U->R)
    (Ecl:L->bool) (cl0:U->L) (rep0:L->U) n.
     module Ar (G,e) /\ ring_homomorphism (r,Ar) sc /\
     abelian_group Ug /\ H subgroup_of Ug /\ D subgroup_of Ug /\
     (!u. u IN group_carrier Ug ==> dm u IN ring_carrier Ar) /\
     (!u u' x. u IN group_carrier Ug /\ u' IN group_carrier Ug /\
               x IN group_carrier G
               ==> e (dm u) (e (dm u') x) = e (dm (group_mul Ug u u')) x) /\
     (!h x. h IN H /\ x IN group_carrier G ==> e (dm h) x = x) /\
     FINITE D0 /\ FINITE b /\ D0 SUBSET group_carrier Ug /\
     (!u. u IN group_carrier Ug
          ==> ?!d0. d0 IN D0 /\ group_mul Ug u (group_inv Ug d0) IN H) /\
     b SUBSET group_carrier G /\
     (!x. x IN group_carrier G
          ==> ?!c. EXTENSIONAL (D0 CROSS b) c /\
                   (!z. z IN D0 CROSS b ==> c z IN ring_carrier r) /\
                   x = group_sum G (D0 CROSS b)
                        (\z. e (sc (c z)) (e (dm (FST z)) (SND z)))) /\
     (!d. d IN D ==> psi d IN ring_carrier r) /\
     (!d d'. d IN D /\ d' IN D
             ==> psi (group_mul Ug d d') = ring_mul r (psi d) (psi d')) /\
     (!d. d IN D /\ d IN H ==> psi d = ring_1 r) /\
     FINITE Ecl /\
     (!u. u IN group_carrier Ug ==> cl0 u IN Ecl) /\
     (!u u'. u IN group_carrier Ug /\ u' IN group_carrier Ug
             ==> (cl0 u = cl0 u' <=>
                  ?hh dv. hh IN H /\ dv IN D /\
                          u = group_mul Ug hh (group_mul Ug dv u'))) /\
     (!be. be IN Ecl ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) /\
     n = module_span Ar (G,e)
          {group_mul G (e (dm d) y) (group_inv G (e (sc (psi d)) y)) |
           d,y | d IN D /\ y IN group_carrier G}
     ==> !x. x IN group_carrier(FST(quotient_module (G,e) n))
             ==> ?!c. EXTENSIONAL (Ecl CROSS b) c /\
                      (!z. z IN Ecl CROSS b ==> c z IN ring_carrier r) /\
                      x = group_sum (FST(quotient_module (G,e) n))
                           (Ecl CROSS b)
                           (\z. SND(quotient_module (G,e) n) (sc (c z))
                                 (right_coset G n
                                   (e (dm (rep0 (FST z))) (SND z))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["mod"; "sch"; "ab"; "hH"; "hD"; "dmc"; "dmm"; "dmt"; "fD0"; "fb";
    "D0c"; "D0r"; "bc"; "bas"; "pc"; "mult"; "ker"; "fE"; "clE"; "cliff";
    "rep"; "ndef"]) THEN
  SUBGOAL_THEN
   `(!x:U. x IN H ==> x IN group_carrier Ug) /\
    (!x:U. x IN D ==> x IN group_carrier Ug) /\
    (!x:U. x IN D0 ==> x IN group_carrier Ug) /\
    (!y:B. y IN b ==> y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hH" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "hD" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "D0c" MP_TAC THEN USE_THEN "bc" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "mod" (ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r ==> (sc:R->S) c IN ring_carrier Ar`
  ASSUME_TAC THENL
   [USE_THEN "sch" MP_TAC THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d0 y. d0 IN D0 /\ y IN b
           ==> (e:S->B->B) ((dm:U->S) d0) y IN group_carrier G`
  (LABEL_TAC "wG") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (Ar:S ring) (G:B group,e:S->B->B) n`
  ASSUME_TAC THENL
   [USE_THEN "ndef" SUBST1_TAC THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!dv x. dv IN D /\ x IN group_carrier G
           ==> right_coset G n ((e:S->B->B) ((dm:U->S) dv) x) =
               right_coset G n (e ((sc:R->S) ((psi:U->R) dv)) x)`
  (LABEL_TAC "gen") THENL
   [USE_THEN "ndef" SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `D:U->bool`;
                   `dm:U->S`; `\d:U. (sc:R->S) ((psi:U->R) d)`; `dv:U`;
                   `x:B`]
      ML_PSI_SPAN_COSET) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fl:B->R.
      (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
      (!x y. x IN group_carrier G /\ y IN group_carrier G
             ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
      (!dv x. dv IN D /\ x IN group_carrier G
              ==> fl((e:S->B->B) ((dm:U->S) dv) x) =
                  fl(e ((sc:R->S) ((psi:U->R) dv)) x))
      ==> !u. u IN n ==> fl u = ring_0 r`
  (LABEL_TAC "kill" o EQT_INTRO) THENL
   [USE_THEN "ndef" SUBST1_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`;
                   `fl:B->R`; `D:U->bool`; `dm:U->S`;
                   `\d:U. (sc:R->S) ((psi:U->R) d)`]
      ML_PSI_SPAN_KILL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ndef" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n:B->bool`]
    ML_PSI_QUOTIENT_MAP) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR])
   (ml_psi_label_conjuncts ["onto"; "pqh"; "pqs"; "pqi"])) THEN
  ABBREV_TAC `Q0 = FST(quotient_module (G:B group,e:S->B->B) n)` THEN
  ABBREV_TAC `e0 = SND(quotient_module (G:B group,e:S->B->B) n)` THEN
  ABBREV_TAC `pq = right_coset (G:B group) n` THEN
  MP_TAC(ISPECL [`Ug:U group`; `H:U->bool`; `D:U->bool`; `r:R ring`;
                 `psi:U->R`; `Ecl:L->bool`; `cl0:U->L`; `rep0:L->U`]
    ML_PSI_WEIGHT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:U->R`
    (ml_psi_label_conjuncts ["wc"; "w2"; "w3"])) THEN
  SUBGOAL_THEN
   `!be. be IN Ecl ==> (wt:U->R) ((rep0:L->U) be) = ring_1 r`
  (LABEL_TAC "w1") THENL
   [X_GEN_TAC `be:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(rep0:L->U) be IN group_carrier Ug` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "w2"
     (MP_TAC o SPECL [`be:L`; `group_id Ug:U`; `group_id Ug:U`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul Ug (group_id Ug) (group_mul Ug (group_id Ug)
        ((rep0:L->U) be)) = rep0 be`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "ker" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN D
        ==> ?sg. (!d0. d0 IN D0
                       ==> sg d0 IN D0 /\ (cl0:U->L) (sg d0) = cl0 d0 /\
                           (wt:U->R) (sg d0) =
                           ring_mul r ((psi:U->R) d) (wt d0)) /\
                 (!d0 d0'. d0 IN D0 /\ d0' IN D0 /\ sg d0 = sg d0'
                           ==> d0 = d0') /\
                 (!d0 y. d0 IN D0 /\ y IN group_carrier G
                         ==> (e:S->B->B) ((dm:U->S) d) (e (dm d0) y) =
                             e (dm (sg d0)) y)`
  (LABEL_TAC "perm") THENL
   [X_GEN_TAC `d:U` THEN DISCH_TAC THEN
    MATCH_MP_TAC ML_PSI_PERM THEN
    MAP_EVERY EXISTS_TAC
     [`Ar:S ring`; `Ug:U group`; `H:U->bool`; `D:U->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!kq. kq IN (Ecl:L->bool) CROSS (b:B->bool)
         ==> ?fl:B->R.
               (!x. x IN group_carrier G ==> fl x IN ring_carrier r) /\
               (!x y. x IN group_carrier G /\ y IN group_carrier G
                      ==> fl(group_mul G x y) = ring_add r (fl x) (fl y)) /\
               (!a x. a IN ring_carrier r /\ x IN group_carrier G
                      ==> fl((e:S->B->B) ((sc:R->S) a) x) =
                          ring_mul r a (fl x)) /\
               (!d x. d IN D /\ x IN group_carrier G
                      ==> fl(e ((dm:U->S) d) x) =
                          ring_mul r ((psi:U->R) d) (fl x)) /\
               (!a d0 y. a IN ring_carrier r /\ d0 IN D0 /\ y IN b
                         ==> fl(e (sc a) (e (dm d0) y)) =
                             if (cl0:U->L) d0 = FST kq /\ y = SND kq
                             then ring_mul r a ((wt:U->R) d0)
                             else ring_0 r)`
  MP_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`c1:L`; `b1:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`Ar:S ring`; `G:B group`; `e:S->B->B`; `r:R ring`; `sc:R->S`;
      `dm:U->S`; `D0:U->bool`; `b:B->bool`;
      `\z:U#B. (e:S->B->B) ((dm:U->S) (FST z)) (SND z)`;
      `D:U->bool`; `cl0:U->L`; `wt:U->R`; `psi:U->R`; `c1:L`; `b1:B`]
     ML_PSI_FIBER_FL) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `d:U` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        USE_THEN "perm" (MP_TAC o SPEC `d:U`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sg:U->U` THEN
        STRIP_TAC THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]]];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `FL:L#B->B->R` (LABEL_TAC "fl"))] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `\c. (e:S->B->B) ((sc:R->S) c)`;
    `Q0:(B->bool) group`;
    `\c. (e0:S->(B->bool)->(B->bool)) ((sc:R->S) c)`;
    `pq:B->B->bool`; `(D0:U->bool) CROSS (b:B->bool)`;
    `\z:U#B. (e:S->B->B) ((dm:U->S) (FST z)) (SND z)`;
    `(Ecl:L->bool) CROSS (b:B->bool)`;
    `\z:U#B. ((cl0:U->L) (FST z),SND z)`;
    `\kq:L#B. ((rep0:L->U) (FST kq),SND kq)`;
    `FL:L#B->B->R`;
    `\z:U#B. (wt:U->R) (FST z)`] ML_PSI_QB_BASIS) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `Ar:S ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `Ar:S ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
    EXISTS_TAC `Ar:S ring` THEN ASM_REWRITE_TAC[module_homomorphism];
    USE_THEN "onto" ACCEPT_TAC;
    ASM_SIMP_TAC[FINITE_CROSS];
    ASM_SIMP_TAC[FINITE_CROSS];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "bas" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`d0:U`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(d0:U) IN group_carrier Ug /\ y IN group_carrier (G:B group) /\
      (cl0:U->L) d0 IN Ecl`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `(cl0:U->L) d0`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC `rho:U = (rep0:L->U) ((cl0:U->L) d0)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(rho:U) IN group_carrier Ug` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cliff" (MP_TAC o SPECL [`d0:U`; `rho:U`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hh:U` (X_CHOOSE_THEN `dv:U`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "deq"))))) THEN
    SUBGOAL_THEN
     `(hh:U) IN group_carrier Ug /\ (dv:U) IN group_carrier Ug`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(wt:U->R) d0 = psi (dv:U)` SUBST1_TAC THENL
     [USE_THEN "deq" SUBST1_TAC THEN EXPAND_TAC "rho" THEN
      USE_THEN "w2" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:S->B->B) ((dm:U->S) (group_mul Ug hh (group_mul Ug dv rho))) y =
      e (dm dv) (e (dm rho) y)`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(e:S->B->B) ((dm:U->S) hh) (e (dm (group_mul Ug dv rho)) y)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "dmm" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(e:S->B->B) ((dm:U->S) (group_mul Ug dv rho)) y` THEN
      CONJ_TAC THENL
       [USE_THEN "dmt" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        CONV_TAC SYM_CONV THEN USE_THEN "dmm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "deq" (SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(e:S->B->B) ((dm:U->S) rho) y IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(pq:B->B->bool)
        ((e:S->B->B) ((sc:R->S) ((psi:U->R) dv)) (e ((dm:U->S) rho) y))` THEN
    CONJ_TAC THENL
     [USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "pqs" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    USE_THEN "fl" (MP_TAC o SPEC `(p1:L,p2:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    USE_THEN "fl" (MP_TAC o SPEC `(p1:L,p2:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`c1:L`; `b1:B`; `a:R`; `d0:U`; `y:B`] THEN
    STRIP_TAC THEN
    USE_THEN "fl" (MP_TAC o SPEC `(c1:L,b1:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:R`; `d0:U`; `y:B`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN ACCEPT_TAC;
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`c1:L`; `b1:B`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "fl" (MP_TAC o SPEC `(c1:L,b1:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; STRIP_TAC] THEN
    USE_THEN "kill" (MP_TAC o SPEC `(FL:L#B->B->R) (c1,b1)` o EQT_ELIM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pqi" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Comparison of two character quotients modulo lam (the general form of     *)
(* L4). First: the scalar P maps                                             *)
(* M/n into lam (M/n) iff P M lies in n + lam M, the set                     *)
(* group_setmul G n (IMAGE (e lam) (group_carrier G)) of Library/modules.ml  *)
(* (ML_PSI_QUOTIENT_SMUL_SETMUL).                                            *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_QUOTIENT_SMUL_SETMUL = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) n P lam.
     module Ar (G,e) /\ submodule Ar (G,e) n /\
     P IN ring_carrier Ar /\ lam IN ring_carrier Ar
     ==> ((!x. x IN group_carrier(FST(quotient_module (G,e) n))
               ==> ?y. y IN group_carrier(FST(quotient_module (G,e) n)) /\
                       SND(quotient_module (G,e) n) P x =
                       SND(quotient_module (G,e) n) lam y) <=>
          (!x. x IN group_carrier G
               ==> e P x IN
                   group_setmul G n (IMAGE (e lam) (group_carrier G))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n:B->bool`]
    ML_PSI_QUOTIENT_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "pqs") ASSUME_TAC)))) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  MATCH_MP_TAC(MESON[]
   `(!x:B. Pa x ==> (Qa x <=> Ra x))
    ==> ((!x. Pa x ==> Qa x) <=> (!x. Pa x ==> Ra x))`) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n:B->bool`;
                 `lam:S`; `(e:S->B->B) P x`]
    IN_SETMUL_IMAGE_SMUL_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!y:B. Pa y ==> (Qa y <=> Ra y))
    ==> ((?y. Pa y /\ Qa y) <=> (?y. Pa y /\ Ra y))`) THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If ps2(d) - ps1(d) is a multiple of lam for every d in D, then the span   *)
(* of the differences dm(d) y - ps1(d) y lies in (the span of the            *)
(* differences dm(d) y - ps2(d) y) + lam M: a generator of the first is a    *)
(* generator of the second plus lam (c y), and the right-hand side is a      *)
(* submodule (SUBMODULE_SETMUL_IMAGE_SMUL of Library/modules.ml).            *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_SPAN_SHIFT = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (D:U->bool) (dm:U->S) (ps1:U->S)
    (ps2:U->S) lam.
     module Ar (G,e) /\ lam IN ring_carrier Ar /\
     (!d. d IN D
          ==> dm d IN ring_carrier Ar /\ ps1 d IN ring_carrier Ar /\
              ps2 d IN ring_carrier Ar /\
              ?c. c IN ring_carrier Ar /\
                  ring_sub Ar (ps2 d) (ps1 d) = ring_mul Ar lam c)
     ==> module_span Ar (G,e)
          {group_mul G (e (dm d) y) (group_inv G (e (ps1 d) y)) |
           d,y | d IN D /\ y IN group_carrier G}
         SUBSET
         group_setmul G
          (module_span Ar (G,e)
            {group_mul G (e (dm d) y) (group_inv G (e (ps2 d) y)) |
             d,y | d IN D /\ y IN group_carrier G})
          (IMAGE (e lam) (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SETMUL_IMAGE_SMUL] THEN
  X_GEN_TAC `z:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:U` (X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:U`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:S`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ceq")))))) THEN
  SUBGOAL_THEN
   `(e:S->B->B) ((dm:U->S) d) y IN group_carrier G /\
    e ((ps1:U->S) d) y IN group_carrier G /\
    e ((ps2:U->S) d) y IN group_carrier G /\
    e (c:S) y IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul G ((e:S->B->B) ((dm:U->S) d) y)
       (group_inv G (e ((ps2:U->S) d) y))`;
    `(e:S->B->B) c y`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`d:U`; `y:B`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN
     `(e:S->B->B) lam (e c y) =
      group_mul G (e ((ps2:U->S) d) y) (group_inv G (e ((ps1:U->S) d) y))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(e:S->B->B) (ring_mul Ar lam c) y` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ceq" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[GSYM group_div] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SUB_SMUL) THEN
        ASM_REWRITE_TAC[]];
      GROUP_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* If n1 lies in n2 + lam M (n2 a submodule), then so does n1 + lam M.       *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_SETMUL_SUBSET = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) n1 n2 lam.
     module Ar (G,e) /\ submodule Ar (G,e) n2 /\ lam IN ring_carrier Ar /\
     n1 SUBSET group_setmul G n2 (IMAGE (e lam) (group_carrier G))
     ==> group_setmul G n1 (IMAGE (e lam) (group_carrier G)) SUBSET
         group_setmul G n2 (IMAGE (e lam) (group_carrier G))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts ["mod"; "sub"; "lc"; "inc"]) THEN
  ABBREV_TAC
   `t2 = group_setmul G n2 (IMAGE ((e:S->B->B) lam) (group_carrier G))` THEN
  SUBGOAL_THEN `(t2:B->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "t2" THEN MATCH_MP_TAC(ISPECL
     [`Ar:S ring`; `G:B group`; `e:S->B->B`] SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN group_carrier G ==> (e:S->B->B) lam w IN t2`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN EXPAND_TAC "t2" THEN
    REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:B`; `w:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN
      MATCH_MP_TAC(ISPECL
       [`Ar:S ring`; `G:B group`; `e:S->B->B`] SUBMODULE_IMP_SUBGROUP) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      USE_THEN "mod" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_SETMUL_IMAGE_SMUL] THEN
  X_GEN_TAC `z:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "inc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE TWO CHARACTER QUOTIENTS HAVE THE SAME REDUCTION MODULO lam, in the    *)
(* only form needed (L4): if lam divides ps2(d) - ps1(d)                     *)
(* and ps1(d) - ps2(d) for every d in D, then n1 + lam M = n2 + lam M for    *)
(* the spans n1, n2 of the differences dm(d) y - ps1(d) y and dm(d) y -      *)
(* ps2(d) y, so a scalar P maps M/n1 into lam (M/n1) iff it maps M/n2 into   *)
(* lam (M/n2).                                                               *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_CHAR_LAM = prove
 (`!(Ar:S ring) (G:B group) (e:S->B->B) (D:U->bool) (dm:U->S) (ps1:U->S)
    (ps2:U->S) lam P n1 n2.
     module Ar (G,e) /\ lam IN ring_carrier Ar /\ P IN ring_carrier Ar /\
     (!d. d IN D
          ==> dm d IN ring_carrier Ar /\ ps1 d IN ring_carrier Ar /\
              ps2 d IN ring_carrier Ar /\
              (?c. c IN ring_carrier Ar /\
                   ring_sub Ar (ps2 d) (ps1 d) = ring_mul Ar lam c) /\
              (?c. c IN ring_carrier Ar /\
                   ring_sub Ar (ps1 d) (ps2 d) = ring_mul Ar lam c)) /\
     n1 = module_span Ar (G,e)
           {group_mul G (e (dm d) y) (group_inv G (e (ps1 d) y)) |
            d,y | d IN D /\ y IN group_carrier G} /\
     n2 = module_span Ar (G,e)
           {group_mul G (e (dm d) y) (group_inv G (e (ps2 d) y)) |
            d,y | d IN D /\ y IN group_carrier G}
     ==> ((!x. x IN group_carrier(FST(quotient_module (G,e) n1))
               ==> ?y. y IN group_carrier(FST(quotient_module (G,e) n1)) /\
                       SND(quotient_module (G,e) n1) P x =
                       SND(quotient_module (G,e) n1) lam y) <=>
          (!x. x IN group_carrier(FST(quotient_module (G,e) n2))
               ==> ?y. y IN group_carrier(FST(quotient_module (G,e) n2)) /\
                       SND(quotient_module (G,e) n2) P x =
                       SND(quotient_module (G,e) n2) lam y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["mod"; "lc"; "Pc"; "dh"; "n1"; "n2"]) THEN
  SUBGOAL_THEN
   `submodule (Ar:S ring) (G:B group,e:S->B->B) n1 /\
    submodule Ar (G,e) n2`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "n1" SUBST1_TAC THEN USE_THEN "n2" SUBST1_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n1 SUBSET
    group_setmul G n2 (IMAGE ((e:S->B->B) lam) (group_carrier G)) /\
    n2 SUBSET group_setmul G n1 (IMAGE (e lam) (group_carrier G))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "n1" SUBST1_TAC THEN USE_THEN "n2" SUBST1_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC ML_PSI_SPAN_SHIFT THEN
    USE_THEN "mod" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "lc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dh" (fun th -> SMT_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "n1" (K ALL_TAC) THEN REMOVE_THEN "n2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n2:B->bool`;
                 `P:S`; `lam:S`] ML_PSI_QUOTIENT_SMUL_SETMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ar:S ring`; `G:B group`; `e:S->B->B`; `n1:B->bool`;
                 `P:S`; `lam:S`] ML_PSI_QUOTIENT_SMUL_SETMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_setmul G n1 (IMAGE ((e:S->B->B) lam) (group_carrier G)) =
    group_setmul G n2 (IMAGE (e lam) (group_carrier G))`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC ML_PSI_SETMUL_SUBSET THEN
  EXISTS_TAC `Ar:S ring` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE HECKE SIDE: the two main statements, by instantiation. The            *)
(* module is M'_Q = cohcarrier_tw_ml r p N Tp Q Sp k alg th over the         *)
(* localized polynomial ring cohcarrier_ml_at_ring; the group of operators   *)
(* is the unit group of Z/L, L = cohcarrier_tw_level N Q, acting through the *)
(* diamond variables frac(poly_var(INR d)); H is cohcarrier_tw_units; the    *)
(* scalars of r come along frac o poly_const r. What is used of the module:  *)
(* MODULE_COHCARRIER_ML_AT_GENS (FLT/heckeopcomm.ml) and the lemmas          *)
(* ra81_frac_facts, ra79_ml_diam_mul, ra79_ml_diam_triv on the fraction map  *)
(* and the diamond variables (ML_IAC_RA81_FRAC_FACTS,                        *)
(* ML_IAC_RA79_ML_DIAM_MUL, ML_IAC_RA79_ML_DIAM_TRIV of ml_q_iacore.ml).     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* L1. D is a submonoid of the units of Z/L, hence a subgroup                *)
(* (FINITE_SUBGROUP_OF_SETWISE); psi is multiplicative on D and 1 on         *)
(* D INTER H. Every element of the psi-quotient is a unique r-combination    *)
(* of the classes of the <rep0 be> e, (be,e) in Ecl CROSS b. The             *)
(* hypothesis psi(1) = 1 is not used (it follows).                           *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_QUOTIENT_BASIS = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R) (D0:int->bool)
    (b:((int^2^2->R)#((num+int->num)->R)->bool)->bool)
    (Ecl:(num->num)->bool) (cl0:int->num->num) (rep0:(num->num)->int).
    ~((cohcarrier_tw_level N Q) = 0) /\ (!v:num. v IN Tp UNION Q ==> v
    divides (cohcarrier_tw_level N Q)) /\ field k /\ ring_homomorphism (r,k)
    alg /\ (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp ==> th x
    IN ring_carrier k) /\ cohcarrier_tw_free_basis r p N Tp Q Sp k alg th D0
    b /\ D SUBSET (group_carrier(unit_group (integer_mod_ring
    (cohcarrier_tw_level N Q)))) /\ ring_1 (integer_mod_ring
    (cohcarrier_tw_level N Q)) IN D /\ (!d d'. d IN D /\ d' IN D ==>
    ring_mul (integer_mod_ring (cohcarrier_tw_level N Q)) d d' IN D /\ psi
    (ring_mul (integer_mod_ring (cohcarrier_tw_level N Q)) d d') = ring_mul
    r (psi d) (psi d')) /\ (!d. d IN D ==> psi d IN ring_carrier r) /\ psi
    (ring_1 (integer_mod_ring (cohcarrier_tw_level N Q))) = ring_1 r /\ (!d.
    d IN D /\ d IN cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION
    Q) ==> psi d = ring_1 r) /\ FINITE Ecl /\ (!u. u IN
    (group_carrier(unit_group (integer_mod_ring (cohcarrier_tw_level N Q))))
    ==> cl0 u IN Ecl) /\ (!u u'. u IN (group_carrier(unit_group
    (integer_mod_ring (cohcarrier_tw_level N Q)))) /\ u' IN
    (group_carrier(unit_group (integer_mod_ring (cohcarrier_tw_level N Q))))
    ==> (cl0 u = cl0 u' <=> ?hh dv. hh IN cohcarrier_tw_units p
    (cohcarrier_tw_level N Q) (Tp UNION Q) /\ dv IN D /\ u = ring_mul
    (integer_mod_ring (cohcarrier_tw_level N Q)) hh (ring_mul
    (integer_mod_ring (cohcarrier_tw_level N Q)) dv u'))) /\ (!be. be IN Ecl
    ==> rep0 be IN D0 /\ cl0 (rep0 be) = be) ==> !x. x IN group_carrier(FST
    (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi)) ==> ?!c.
    EXTENSIONAL (Ecl CROSS b) c /\ (!z. z IN Ecl CROSS b ==> c z IN
    ring_carrier r) /\ x = group_sum (FST (cohcarrier_tw_char_quotient r p N
    Tp Q Sp k alg th D psi)) (Ecl CROSS b) (\z. SND
    (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi)
    ((cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th)
    (poly_const r (c z))) (right_coset (FST (cohcarrier_tw_ml r p N Tp Q Sp
    k alg th)) (cohcarrier_tw_char_span r p N Tp Q Sp k alg th D psi) (SND
    (cohcarrier_tw_ml r p N Tp Q Sp k alg th) ((cohcarrier_ml_at_frac r
    (cohcarrier_tw_level N Q) Sp k alg th) (poly_var r (INR (rep0 (FST
    z))))) (SND z))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_free_basis; cohcarrier_tw_char_quotient;
              cohcarrier_tw_char_span] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `Hq = cohcarrier_tw_units p L (Tp UNION Q)` THEN
  REWRITE_TAC[CONJUNCT2 UNIT_GROUP] THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["Lnz"; "Ldiv"; "fk"; "alg"; "thc"; "fD0"; "fb"; "D0c"; "D0r"; "bc";
    "bas0"; "Dc"; "D1"; "Dm"; "pc"; "p1"; "ker"; "fE"; "clE"; "cliff";
    "rep"]) THEN
  SUBGOAL_THEN `(Hq:int->bool) subgroup_of unit_group(integer_mod_ring L)`
  (LABEL_TAC "hH") THENL
   [EXPAND_TAC "Hq" THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_ml_at (r:R ring) L Hq Sp (k:K ring) alg th =
    cohcarrier_tw_ml r p N Tp Q Sp k alg th`
  (LABEL_TAC "mleq") THENL
   [MAP_EVERY EXPAND_TAC ["Hq"; "L"] THEN REWRITE_TAC[cohcarrier_tw_ml];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `Hq:int->bool`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`; `th:num+int->K`]
    MODULE_COHCARRIER_ML_AT_GENS) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN
  DISCH_THEN(LABEL_TAC "mML") THEN
  USE_THEN "mML" (LABEL_TAC "mms" o MATCH_MP MODULE_MUL_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `Sp:num->bool`; `k:K ring`;
                 `alg:R->K`; `th:num+int->K`] ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ml_psi_label_conjuncts ["sch"; "dmc"; "frm"; "fr1"]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
              (poly_const r c) IN
            ring_carrier(cohcarrier_ml_at_ring r L Sp k alg th)`
  (LABEL_TAC "scc") THENL
   [USE_THEN "sch" MP_TAC THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:int. x IN D0
             ==> x IN group_carrier(unit_group(integer_mod_ring L))) /\
    (!y. y IN b
         ==> y IN group_carrier
                   (FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring)
                         alg th)))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "D0c" MP_TAC THEN USE_THEN "bc" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:int->bool) subgroup_of unit_group(integer_mod_ring L)`
  (LABEL_TAC "hD") THENL
   [MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`; `D:int->bool`]
      FINITE_SUBGROUP_OF_SETWISE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(integer_mod_ring L)` THEN
      ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
      USE_THEN "Dc" MP_TAC THEN
      REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_1 (integer_mod_ring L)` THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM; CONJUNCT2 UNIT_GROUP] THEN
      USE_THEN "Dm" (fun th -> MESON_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) L Sp (k:K ring) alg th`;
    `FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th)`;
    `SND(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th)`;
    `r:R ring`;
    `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th o
     poly_const r`;
    `unit_group(integer_mod_ring L)`;
    `Hq:int->bool`;
    `\d:int. cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
               (poly_var r (INR d))`;
    `D0:int->bool`;
    `b:((int^2^2->R)#((num+int->num)->R)->bool)->bool`;
    `D:int->bool`; `psi:int->R`; `Ecl:(num->num)->bool`;
    `cl0:int->num->num`; `rep0:(num->num)->int`]
   ML_PSI_CHAR_BASIS) THEN
  REWRITE_TAC[PAIR; o_THM; CONJUNCT2 UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP];
    MAP_EVERY X_GEN_TAC
     [`u:int`; `u':int`;
      `x:(int^2^2->R)#((num+int->num)->R)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `Hq:int->bool`; `Sp:num->bool`;
                   `k:K ring`; `alg:R->K`; `th:num+int->K`; `u':int`;
                   `u:int`;
                   `x:(int^2^2->R)#((num+int->num)->R)->bool`]
      ML_IAC_RA79_ML_DIAM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    UNDISCH_TAC `u IN group_carrier(unit_group(integer_mod_ring L))` THEN
    UNDISCH_TAC `u' IN group_carrier(unit_group(integer_mod_ring L))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit];
    MAP_EVERY X_GEN_TAC
     [`h:int`; `x:(int^2^2->R)#((num+int->num)->R)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `Hq:int->bool`; `Sp:num->bool`;
                   `k:K ring`; `alg:R->K`; `th:num+int->K`; `h:int`;
                   `x:(int^2^2->R)#((num+int->num)->R)->bool`]
      ML_IAC_RA79_ML_DIAM_TRIV) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "bas0" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC(MESON[]
     `(!c:C. Pa c <=> Pb c) ==> (?!c. Pa c) ==> (?!c. Pb c)`) THEN
    GEN_TAC THEN
    MATCH_MP_TAC(TAUT
     `(b ==> (c <=> c')) ==> (a /\ b /\ c <=> a /\ b /\ c')`) THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_CROSS];
    USE_THEN "Dm" (fun th -> MESON_TAC[th]);
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* L4. For P in the Hecke polynomial ring and lam dividing psi(d) - 1 for    *)
(* every d in D: P maps the trivial-character quotient into lam times itself *)
(* iff it does so on the psi-quotient. Instance of ML_PSI_CHAR_LAM with      *)
(* ps1 = the constant 1, ps2 = the constants psi(d); the divisibility in r   *)
(* passes to the localized ring along the ring homomorphism                  *)
(* frac o poly_const r. Neither the multiplicativity of psi nor any          *)
(* property of D beyond D SUBSET units is used.                              *)
(* ------------------------------------------------------------------------- *)

let ML_PSI_QUOTIENT_LAM = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (Sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (D:int->bool) (psi:int->R) (lam:R) P.
    ~((cohcarrier_tw_level N Q) = 0) /\ (!v:num. v IN Tp UNION Q ==> v
    divides (cohcarrier_tw_level N Q)) /\ field k /\ ring_homomorphism (r,k)
    alg /\ (!x. x IN cohcarrier_gens (cohcarrier_tw_level N Q) Sp ==> th x
    IN ring_carrier k) /\ D SUBSET (group_carrier(unit_group
    (integer_mod_ring (cohcarrier_tw_level N Q)))) /\ lam IN ring_carrier r
    /\ (!d. d IN D ==> psi d IN ring_carrier r /\ ring_divides r lam
    (ring_sub r (psi d) (ring_1 r))) /\ P IN
    ring_carrier(cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) Sp k alg
    th) ==> ((!x. x IN group_carrier(FST (cohcarrier_tw_char_quotient r p N
    Tp Q Sp k alg th D (\d. ring_1 r))) ==> ?y. y IN group_carrier(FST
    (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D (\d. ring_1 r)))
    /\ SND (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D (\d. ring_1
    r)) P x = SND (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D (\d.
    ring_1 r)) ((cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg
    th) (poly_const r lam)) y) <=> (!x. x IN group_carrier(FST
    (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi)) ==> ?y. y IN
    group_carrier(FST (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D
    psi)) /\ SND (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi)
    P x = SND (cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th D psi)
    ((cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) Sp k alg th)
    (poly_const r lam)) y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_char_span] THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `Hq = cohcarrier_tw_units p L (Tp UNION Q)` THEN
  DISCH_THEN(ml_psi_label_conjuncts
   ["Lnz"; "Ldiv"; "fk"; "alg"; "thc"; "Dc"; "lc"; "dh"; "Pc"]) THEN
  SUBGOAL_THEN `(Hq:int->bool) subgroup_of unit_group(integer_mod_ring L)`
  (LABEL_TAC "hH") THENL
   [EXPAND_TAC "Hq" THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_ml_at (r:R ring) L Hq Sp (k:K ring) alg th =
    cohcarrier_tw_ml r p N Tp Q Sp k alg th`
  (LABEL_TAC "mleq") THENL
   [MAP_EVERY EXPAND_TAC ["Hq"; "L"] THEN REWRITE_TAC[cohcarrier_tw_ml];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `Hq:int->bool`; `Sp:num->bool`;
                 `k:K ring`; `alg:R->K`; `th:num+int->K`]
    MODULE_COHCARRIER_ML_AT_GENS) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN
  DISCH_THEN(LABEL_TAC "mML") THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `Sp:num->bool`; `k:K ring`;
                 `alg:R->K`; `th:num+int->K`] ML_IAC_RA81_FRAC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "sch" (CONJUNCT1 th) THEN
                       LABEL_TAC "dmc" (CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "sch" (LABEL_TAC "hsub" o REWRITE_RULE[o_THM] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  USE_THEN "sch" (LABEL_TAC "hmul" o REWRITE_RULE[o_THM] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
              (poly_const r c) IN
            ring_carrier(cohcarrier_ml_at_ring r L Sp k alg th)`
  (LABEL_TAC "scc") THENL
   [USE_THEN "sch" MP_TAC THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_ml_at_ring (r:R ring) L Sp (k:K ring) alg th`;
    `FST(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th)`;
    `SND(cohcarrier_tw_ml (r:R ring) p N Tp Q Sp (k:K ring) alg th)`;
    `D:int->bool`;
    `\d:int. cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
               (poly_var r (INR d))`;
    `\d:int. cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
               (poly_const r (ring_1 r))`;
    `\d:int. cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
               (poly_const r ((psi:int->R) d))`;
    `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
      (poly_const r lam)`;
    `P:((num+int->num)->R)#((num+int->num)->R)->bool`]
   ML_PSI_CHAR_LAM) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "scc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    REFL_TAC;
    REFL_TAC] THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  USE_THEN "dh" (MP_TAC o SPEC `d:int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c0:R`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ceq")))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "dmc" MATCH_MP_TAC THEN
    USE_THEN "Dc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "scc" MATCH_MP_TAC THEN REWRITE_TAC[RING_1];
    USE_THEN "scc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC
     `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
        (poly_const r (c0:R))` THEN
    CONJ_TAC THENL
     [USE_THEN "scc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
        (poly_const r (ring_sub r ((psi:int->R) d) (ring_1 r)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "hsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_1];
      USE_THEN "ceq" SUBST1_TAC THEN USE_THEN "hmul" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    EXISTS_TAC
     `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
        (poly_const r (ring_neg r (c0:R)))` THEN
    CONJ_TAC THENL
     [USE_THEN "scc" MATCH_MP_TAC THEN MATCH_MP_TAC RING_NEG THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cohcarrier_ml_at_frac (r:R ring) L Sp (k:K ring) alg th
        (poly_const r (ring_sub r (ring_1 r) ((psi:int->R) d)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "hsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_1 r) ((psi:int->R) d) =
      ring_mul r lam (ring_neg r c0)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_neg r (ring_sub r ((psi:int->R) d) (ring_1 r))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_SUB THEN
        ASM_REWRITE_TAC[RING_1];
        USE_THEN "ceq" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MUL_RNEG THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "hmul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_NEG THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_q_psiquot_saved_interface;;
type_invention_error := ml_q_psiquot_saved_tie;;
