(* ========================================================================= *)
(* Freeness of the Hecke modules at Taylor-Wiles levels over the group ring  *)
(* of the diamond operators.                                                 *)
(*                                                                           *)
(* Let L = N * prod Q be a Taylor-Wiles level, th the eigensystem at L made  *)
(* from thetabar and a root al q of the Hecke polynomial at each prime q of  *)
(* Q, H the group of the units modulo L that are p'-elements modulo every    *)
(* prime of Tp UNION Q (cohcarrier_tw_units p L (Tp UNION Q)), and X the     *)
(* module Hom(Gamma_H(L),O) localized at th (cohcarrier_ml_at). The diamond  *)
(* operators make X a module over the group ring O[G] of G = (Z/L)* / H, and *)
(* X is free of finite rank over O[G]: there are finite sets D0 of           *)
(* representatives of G and bs of elements of X such that the <d> b, d in    *)
(* D0, b in bs, form a basis of X over O (cohcarrier_tw_free):               *)
(*                                                                           *)
(*   IA_TW_FREE_HYP_DISCHARGE                                                *)
(*                                                                           *)
(* Proof. G is a finite p-group (COHCARRIER_TW_UNITS_QUOTIENT_PGROUP) and X  *)
(* is a finitely generated torsion-free module over the complete discrete    *)
(* valuation ring O (COHCARRIER_ML_AT_FINITE_FREE_TORSION_FREE). For such a  *)
(* module it is enough that every element of norm zero lies in the           *)
(* augmentation span and that every invariant is a norm                      *)
(* (QH_PGROUP_GROUP_RING_FAMILY_BASIS). Before localization the norm of      *)
(* Hom(Gamma_H(L),O) is i o tr, with tr the transfer to Hom(Gamma_0(L),O)    *)
(* and i the restriction, which is injective. After localization at th the   *)
(* kernel of tr is the span of the <d> x - x                                 *)
(* (COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE, for a prime r as in        *)
(* IA_TW_TRANSFER_PRIME_EXISTS) and i stays injective: so an element of norm *)
(* zero lies in the augmentation span                                        *)
(* (GROUP_MODULE_LOCALIZATION_NORM_KERNEL). And tr is onto, while for a      *)
(* prime l outside S, not dividing L, with th(T_l) different from l + 1 in k *)
(* (IA_THETA_FROB_NON_EISENSTEIN_PRIME) the operator T_l - (l + 1),          *)
(* invertible after localization, carries the invariants of                  *)
(* Hom(Gamma_H(L),O) into the image of i                                     *)
(* (COHCARRIER_HECKEDATA_INVARIANT_I_DEG): so every invariant is a norm      *)
(* (GROUP_MODULE_LOCALIZATION_INVARIANT_NORM). This gives elements b i of X  *)
(* whose translates <d> b i, d in G, form a basis over O                     *)
(* (COHCARRIER_ML_AT_DELTA_GROUP_RING_BASIS), put into the format of         *)
(* cohcarrier_tw_free by COHCARRIER_ML_AT_FREE_BASIS_OF_GROUP_RING_BASIS.    *)
(*                                                                           *)
(* The first part of the file holds the general lemmas: on groups, sums,     *)
(* modules, modules of a group and localization.                             *)
(* ========================================================================= *)

let iatwfreedirect_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohtransferlocal.ml";;
type_invention_error := false;;
needs "FLT/iaavoid.ml";;
type_invention_error := false;;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := false;;
needs "FLT/iatwauxprime.ml";;
type_invention_error := false;;
needs "FLT/heckedatamlfree.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
type_invention_error := false;;
needs "FLT/iatwcoinvdirect.ml";;
type_invention_error := iatwfreedirect_saved_tie;;

let iatwfreedirect_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas: groups, sums, modules of a group and localization.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A quotient group all of whose elements have order dividing p^a: if the    *)
(* p^a-th power of every element of G lies in the normal subgroup n, then    *)
(* G / n is a p-group.                                                       *)
(* ------------------------------------------------------------------------- *)

let PGROUP_QUOTIENT_GROUP_POW_IN = prove
 (`!(G:A group) n p a.
        n normal_subgroup_of G /\ prime p /\
        (!x. x IN group_carrier G ==> group_pow G x (p EXP a) IN n)
        ==> pgroup {p} (quotient_group G n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pgroup; IN_SING] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:A->bool`] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`quotient_group G (n:A->bool)`; `right_coset G n (x:A)`;
                 `p EXP a`] GROUP_POW_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[QUOTIENT_GROUP_POW_EQ_ID] THEN DISCH_TAC] THEN
  ASM_MESON_TAC[DIVIDES_TRANS; PRIME_DIVEXP; DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The chosen element of a coset: for an element c of a quotient group G / n *)
(* the element CHOICE c lies in c, c lies in G, and c is the coset of        *)
(* CHOICE c.                                                                 *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_GROUP_CHOICE = prove
 (`!G (n:A->bool) c.
        n normal_subgroup_of G /\ c IN group_carrier(quotient_group G n)
        ==> CHOICE c IN c /\ c SUBSET group_carrier G /\
            right_coset G n (CHOICE c) = c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(x:A) IN right_coset G n x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RIGHT_COSET_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `right_coset G n (x:A) SUBSET group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `CHOICE(right_coset G n (x:A)) IN right_coset G n x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CHOICE_DEF THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CHOICE(right_coset G n (x:A)) IN group_carrier G`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`;
                 `CHOICE(right_coset G n (x:A))`; `x:A`]
    RIGHT_COSETS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`;
                 `CHOICE(right_coset G n (x:A))`] IN_RIGHT_COSET_SELF) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the fibres of a homomorphism pq from G onto D, chosen  *)
(* inside a set hr of G that meets every fibre: the set D0 of the chosen     *)
(* elements lies in hr, is finite when D is, is mapped bijectively onto D by *)
(* pq, and every element of G is congruent modulo the kernel of pq to        *)
(* exactly one element of D0 (the argument stands inside a proof of          *)
(* FLT/iatwauxbridge.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_SECTION_REPRESENTATIVES = prove
 (`!(G:A group) (D:B group) (pq:A->B) (hr:A->bool) D0.
     group_homomorphism (G,D) pq /\ hr SUBSET group_carrier G /\
     (!d. d IN group_carrier D ==> ?u. u IN hr /\ pq u = d) /\
     D0 = IMAGE (\d. @u. u IN hr /\ pq u = d) (group_carrier D)
     ==> D0 SUBSET hr /\
         (FINITE(group_carrier D) ==> FINITE D0) /\
         (!d0. d0 IN D0
               ==> pq d0 IN group_carrier D /\
                   (@u. u IN hr /\ pq u = pq d0) = d0) /\
         (!d. d IN group_carrier D ==> ?!d0. d0 IN D0 /\ pq d0 = d) /\
         (!u. u IN group_carrier G
              ==> ?!d0. d0 IN D0 /\
                        group_mul G u (group_inv G d0) IN
                        group_kernel (G,D) pq)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. (!d. d IN group_carrier D ==> s d IN hr /\ (pq:A->B) (s d) = d) /\
        (!d. d IN group_carrier D ==> (@u. u IN hr /\ pq u = d) = s d) /\
        D0 = IMAGE s (group_carrier D)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\d. @u. u IN hr /\ (pq:A->B) u = d` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `!d. d IN group_carrier D ==> (s:B->A) d IN group_carrier G`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (pq:A->B) x IN group_carrier D`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u d. u IN group_carrier G /\ d IN group_carrier G
          ==> (group_mul G u (group_inv G d) IN group_kernel (G,D) pq <=>
               (pq:A->B) u = pq d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`D:B group`; `(pq:A->B) u`;
                     `group_inv D ((pq:A->B) d)`] GROUP_RINV_UNIQUE) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `(s:B->A) d` THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(s:B->A) ((pq:A->B) u)` THEN ASM_SIMP_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients are unique: if a finite family y of a module is linearly     *)
(* independent (a combination that vanishes has zero coefficients), two      *)
(* combinations with the same value have the same coefficients (the argument *)
(* stands inside a proof of FLT/iatwauxbridge.ml).                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_SUM_UNIQUE = prove
 (`!r (G:L group) (e:A->L->L) (Z:I->bool) (y:I->L).
     module r (G,e) /\ FINITE Z /\
     (!z. z IN Z ==> y z IN group_carrier G) /\
     (!c. (!z. z IN Z ==> c z IN ring_carrier r) /\
          group_sum G Z (\z. e (c z) (y z)) = group_id G
          ==> !z. z IN Z ==> c z = ring_0 r)
     ==> !c1 c2.
           (!z. z IN Z ==> c1 z IN ring_carrier r /\ c2 z IN ring_carrier r)
             /\
           group_sum G Z (\z. e (c1 z) (y z)) =
           group_sum G Z (\z. e (c2 z) (y z))
           ==> !z. z IN Z ==> c1 z = c2 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SUB_SMUL) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN Z ==> (e:A->L->L) ((c1:I->A) z) (y z) IN
    group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN Z ==> (e:A->L->L) ((c2:I->A) z) (y z) IN
    group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\z. ring_sub r ((c1:I->A) z) (c2 z)`) THEN
  REWRITE_TAC[RING_SUB] THEN ANTS_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[RING_SUB_EQ_0]] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G Z (\z. group_mul G ((e:A->L->L) ((c1:I->A) z) (y z))
                        (group_inv G (e ((c2:I->A) z) (y z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[group_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:L group`; `Z:I->bool`;
                 `\z. (e:A->L->L) ((c1:I->A) z) (y z)`;
                 `\z. group_inv G ((e:A->L->L) ((c2:I->A) z) (y z))`]
    ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:L group`; `Z:I->bool`;
                 `\z. (e:A->L->L) ((c2:I->A) z) (y z)`]
    ABELIAN_GROUP_SUM_INV) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A double sum in an abelian group is the sum over the product set (from    *)
(* the same proof).                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_NESTED_CROSS = prove
 (`!(G:L group) (Ix:J->bool) (D:C->bool) (f:J->C->L).
     abelian_group G /\ FINITE Ix /\ FINITE D /\
     (!j d. j IN Ix /\ d IN D ==> f j d IN group_carrier G)
     ==> group_sum G Ix (\j. group_sum G D (\d. f j d)) =
         group_sum G (Ix CROSS D) (\z. f (FST z) (SND z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:L group`; `Ix:J->bool`; `D:C->bool`; `f:J->C->L`]
    GROUP_SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a basis indexed by pairs. Let y j d, j in Ix, d in D, be a   *)
(* linearly independent family of the module G over r such that every        *)
(* element of the set W is a combination of it. Let Psi be an injective      *)
(* homomorphism from an abelian group G2 to G with values in W, dd a         *)
(* bijection from D0 onto D, bb an injective family of G2 indexed by Ix, and *)
(* act a d0 maps with Psi (act a d0 (bb j)) = a (y j (dd d0)). Then every    *)
(* element of G2 is the sum of the act (c z) (FST z) (SND z), z in D0 CROSS  *)
(* IMAGE bb Ix, for exactly one extensional function c on that set with      *)
(* values in r (from the same proof).                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_DOUBLE_FAMILY_BASIS_TRANSPORT =
  let ext = prove
   (`!s (c:X#M->A). EXTENSIONAL s c <=> !z. ~(z IN s) ==> c z = ARB`,
    REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]) in
  prove
 (`!r (G:L group) (e:A->L->L) (G2:M group) (Psi:M->L) (W:L->bool)
    (Ix:J->bool) (D:C->bool) (y:J->C->L) (D0:X->bool) (dd:X->C) (bb:J->M)
    (act:A->X->M->M).
     module r (G,e) /\ abelian_group G2 /\ group_homomorphism (G2,G) Psi /\
     (!x x'. x IN group_carrier G2 /\ x' IN group_carrier G2 /\ Psi x = Psi x'
             ==> x = x') /\
     (!x. x IN group_carrier G2 ==> Psi x IN W) /\
     FINITE Ix /\ FINITE D /\
     (!j d. j IN Ix /\ d IN D ==> y j d IN group_carrier G) /\
     (!w. w IN W
          ==> ?c. (!j d. j IN Ix /\ d IN D ==> c j d IN ring_carrier r) /\
                  w = group_sum G Ix
                       (\j. group_sum G D (\d. e (c j d) (y j d)))) /\
     (!c. (!j d. j IN Ix /\ d IN D ==> c j d IN ring_carrier r) /\
          group_sum G Ix (\j. group_sum G D (\d. e (c j d) (y j d))) =
          group_id G
          ==> !j d. j IN Ix /\ d IN D ==> c j d = ring_0 r) /\
     (!d0. d0 IN D0 ==> dd d0 IN D) /\
     (!d. d IN D ==> ?!d0. d0 IN D0 /\ dd d0 = d) /\
     (!j. j IN Ix ==> bb j IN group_carrier G2) /\
     (!j j'. j IN Ix /\ j' IN Ix /\ bb j = bb j' ==> j = j') /\
     (!a j d0. a IN ring_carrier r /\ j IN Ix /\ d0 IN D0
               ==> act a d0 (bb j) IN group_carrier G2 /\
                   Psi (act a d0 (bb j)) = e a (y j (dd d0)))
     ==> !x. x IN group_carrier G2
             ==> ?!c. EXTENSIONAL (D0 CROSS IMAGE bb Ix) c /\
                      (!z. z IN D0 CROSS IMAGE bb Ix ==> c z IN ring_carrier
                        r) /\
                      x = group_sum G2 (D0 CROSS IMAGE bb Ix)
                            (\z. act (c z) (FST z) (SND z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!x x'. x IN group_carrier G2 /\ x' IN group_carrier G2 /\
                      (Psi:M->L) x = Psi x' ==> x = x'` THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MESON[th]
   `!x x'. x IN group_carrier G2 /\ x' IN group_carrier G2
           ==> ((Psi:M->L) x = Psi x' <=> x = x')`)) THEN
  UNDISCH_TAC `!j j'. j IN Ix /\ j' IN Ix /\ (bb:J->M) j = bb j' ==> j = j'`
    THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MESON[th]
   `!j j'. j IN Ix /\ j' IN Ix ==> ((bb:J->M) j = bb j' <=> j = j')`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!a x. a IN ring_carrier r /\ x IN group_carrier G
                      ==> (e:A->L->L) a x IN group_carrier G` ASSUME_TAC
  THENL [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
         REWRITE_TAC[FST; SND] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `s0 = \d:C. @d0:X. d0 IN D0 /\ dd d0 = d` THEN
  SUBGOAL_THEN `!d:C. d IN D ==> (s0:C->X) d IN D0 /\ dd (s0 d) = d`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d0:X. d0 IN D0 ==> (s0:C->X) (dd d0) = d0` ASSUME_TAC
  THENL [ASM_SMT_TAC[EXISTS_UNIQUE_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (D0:X->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (s0:C->X) D` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `d0:X` THEN DISCH_TAC THEN EXISTS_TAC `(dd:X->C) d0` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!z. z IN D0 CROSS IMAGE (bb:J->M) Ix ==> c z IN ring_carrier r)
        ==> (Psi:M->L) (group_sum G2 (D0 CROSS IMAGE bb Ix)
                 (\z. (act:A->X->M->M) (c z) (FST z) (SND z))) =
            group_sum G Ix (\j. group_sum G D
                 (\d. (e:A->L->L) (c ((s0:C->X) d,bb j)) (y j d)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:X#M->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!j d. j IN Ix /\ d IN D
                        ==> (c:X#M->A) ((s0:C->X) d,(bb:J->M) j) IN
                            ring_carrier r` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_CROSS; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `D0 CROSS IMAGE (bb:J->M) Ix =
                  IMAGE (\z:J#C. (s0:C->X) (SND z),bb (FST z)) (Ix CROSS D)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE;
                  EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`d0:X`; `w:M`] THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `j:J` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`j:J`; `(dd:X->C) d0`] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`j:J`; `d:C`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN EXISTS_TAC `j:J` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G2:M group`; `G:L group`; `Psi:M->L`;
                   `IMAGE (\z:J#C. (s0:C->X) (SND z),(bb:J->M) (FST z))
                          (Ix CROSS D)`;
                   `\z:X#M. (act:A->X->M->M) (c z) (FST z) (SND z)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS];
        REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:L group`;
                   `\z:J#C. (s0:C->X) (SND z),(bb:J->M) (FST z)`;
                   `(Psi:M->L) o
                    (\z:X#M. (act:A->X->M->M) (c z) (FST z) (SND z))`;
                   `(Ix:J->bool) CROSS (D:C->bool)`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`j:J`; `d:C`; `j':J`; `d':C`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(bb:J->M) j = bb j'` THEN ASM_SIMP_TAC[];
        UNDISCH_TAC `(s0:C->X) d = s0 d'` THEN
        DISCH_THEN(MP_TAC o AP_TERM `dd:X->C`) THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:L group`; `Ix:J->bool`; `D:C->bool`;
                   `\j d. (e:A->L->L) ((c:X#M->A) ((s0:C->X) d,(bb:J->M) j))
                                       (y j d)`]
      GROUP_SUM_NESTED_CROSS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_THM; FST; SND] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:M` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `(Psi:M->L) x` o
    check (is_exists o rand o snd o dest_forall o concl)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN DISCH_THEN(X_CHOOSE_THEN
    `c:J->C->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c' = RESTRICTION (D0 CROSS IMAGE (bb:J->M) Ix)
          (\z:X#M. (c:J->C->A) (@j. j IN Ix /\ bb j = SND z) (dd (FST z)))`
            THEN
  SUBGOAL_THEN `!j d. j IN Ix /\ d IN D
                 ==> (c':X#M->A) ((s0:C->X) d,(bb:J->M) j) = c j d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(@j'. j' IN Ix /\ (bb:J->M) j' = bb j) = j` ASSUME_TAC THENL
     [MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "c'" THEN
    ASM_SIMP_TAC[RESTRICTION; IN_CROSS; IN_IMAGE; FST; SND] THEN
    TRY COND_CASES_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN D0 CROSS IMAGE (bb:J->M) Ix
                     ==> (c':X#M->A) z IN ring_carrier r` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`d0:X`; `w:M`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:J`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d0:X = (s0:C->X) (dd d0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c':X#M->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "c'" THEN REWRITE_TAC[ext; RESTRICTION] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Psi:M->L) x =
                Psi (group_sum G2 (D0 CROSS IMAGE (bb:J->M) Ix)
                       (\z. (act:A->X->M->M) (c' z) (FST z) (SND z)))`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_SUM]] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN BETA_TAC
    THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `d:C` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[];
  MAP_EVERY X_GEN_TAC [`c1:X#M->A`; `c2:X#M->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. (!z. z IN D0 CROSS IMAGE (bb:J->M) Ix ==> c z IN ring_carrier r)
        ==> (Psi:M->L) (group_sum G2 (D0 CROSS IMAGE bb Ix)
                 (\z. (act:A->X->M->M) (c z) (FST z) (SND z))) =
            group_sum G (Ix CROSS D)
             (\z. (e:A->L->L) (c ((s0:C->X) (SND z),bb (FST z)))
                              (y (FST z) (SND z)))`
  (LABEL_TAC "flatkey") THENL
   [X_GEN_TAC `c:X#M->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `!j d. j IN Ix /\ d IN D
                        ==> (c:X#M->A) ((s0:C->X) d,(bb:J->M) j) IN
                            ring_carrier r` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_CROSS; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:L group`; `Ix:J->bool`; `D:C->bool`;
                   `\j d. (e:A->L->L) ((c:X#M->A) ((s0:C->X) d,(bb:J->M) j))
                                       (y j d)`]
      GROUP_SUM_NESTED_CROSS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:L group`; `e:A->L->L`; `(Ix:J->bool) CROSS
    (D:C->bool)`;
                 `\z:J#C. (y:J->C->L) (FST z) (SND z)`] MODULE_SUM_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    X_GEN_TAC `c:J#C->A` THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j:J d:C. (c:J#C->A) (j,d)` o
      check (is_imp o snd o dest_forall o concl)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:L group`; `Ix:J->bool`; `D:C->bool`;
                   `\j d. (e:A->L->L) ((c:J#C->A) (j,d)) (y j d)`]
      GROUP_SUM_NESTED_CROSS) THEN
    ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\z:J#C. (c1:X#M->A) ((s0:C->X) (SND z),(bb:J->M) (FST z))`;
    `\z:J#C. (c2:X#M->A) ((s0:C->X) (SND z),(bb:J->M) (FST z))`]) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_CROSS; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "flatkey" (fun th ->
      REWRITE_TAC[GSYM(UNDISCH(SPEC `c1:X#M->A` th));
                  GSYM(UNDISCH(SPEC `c2:X#M->A` th))]) THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`d0:X`; `w:M`] THEN
  ASM_CASES_TAC `(d0:X,(w:M)) IN D0 CROSS IMAGE (bb:J->M) Ix` THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[IN_CROSS; IN_IMAGE]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:J`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d0:X = (s0:C->X) (dd d0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    RULE_ASSUM_TAC(REWRITE_RULE[ext]) THEN ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A family bc j, j < nk, of a module over a nontrivial ring is injective if *)
(* its translates dg d (bc j) under maps dg d indexed by a finite group D,   *)
(* dg of the neutral element being the identity, are linearly independent    *)
(* (from the same proof).                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_DOUBLE_FAMILY_INJECTIVE = prove
 (`!r (G:L group) (e:A->L->L) (D:C group) (dg:C->L->L) nk (bc:num->L).
     module r (G,e) /\ ~(ring_1 r = ring_0 r) /\ FINITE(group_carrier D) /\
     (!j. j < nk ==> bc j IN group_carrier G) /\
     (!d x. d IN group_carrier D /\ x IN group_carrier G
            ==> dg d x IN group_carrier G) /\
     (!x. x IN group_carrier G ==> dg (group_id D) x = x) /\
     (!c. (!j d. j < nk /\ d IN group_carrier D ==> c j d IN ring_carrier r)
       /\
          group_sum G {j | j < nk}
           (\j. group_sum G (group_carrier D) (\d. e (c j d) (dg d (bc j)))) =
          group_id G
          ==> !j d. j < nk /\ d IN group_carrier D ==> c j d = ring_0 r)
     ==> !j j'. j < nk /\ j' < nk /\ bc j = bc j' ==> j = j'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = j'` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  ABBREV_TAC `Z = {j:num | j < nk} CROSS group_carrier(D:C group)` THEN
  SUBGOAL_THEN `FINITE(Z:num#C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:L group`; `e:A->L->L`; `Z:num#C->bool`;
                 `\z:num#C. (dg:C->L->L) (SND z) (bc (FST z))`]
    MODULE_SUM_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Z" THEN
      ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `c:num#C->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j d. (c:num#C->A) (j,d)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXPAND_TAC "Z" THEN ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:L group`; `{j:num | j < nk}`;
                     `group_carrier(D:C group)`;
                     `\j d. (e:A->L->L) ((c:num#C->A) (j,d))
                                ((dg:C->L->L) d (bc j))`]
        GROUP_SUM_NESTED_CROSS) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXPAND_TAC "Z" THEN ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[PAIR];
      ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\z:num#C. if z = (j,group_id D) then ring_1 r else ring_0 (r:A ring)`;
    `\z:num#C. if z = (j',group_id D) then ring_1 r else ring_0 (r:A ring)`])
      THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < nk
          ==> group_sum G (Z:num#C->bool)
               (\z. (e:A->L->L)
                     ((\z. if z = (i,group_id D) then ring_1 r else ring_0 r)
                       z)
                     ((\z. (dg:C->L->L) (SND z) (bc (FST z))) z)) =
              bc i`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (Z:num#C->bool)
       (\z. if z = (i,group_id D)
            then (\z. (dg:C->L->L) (SND z) (bc (FST z))) z else group_id G)`
              THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:C`] THEN
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN
      STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_EQ_DELTA o lhand o snd)
      THEN
    ANTS_TAC THENL
     [EXPAND_TAC "Z" THEN
      ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM; GROUP_ID];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(j:num,group_id(D:C group))`) THEN
  EXPAND_TAC "Z" THEN
  ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; GROUP_ID; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of scalars of a group module along a ring homomorphism        *)
(* (statement and proof as in FLT/ml_aut_coeff.ml).                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (G:K group) (M:B group#(C->B->B)) (act:K->B->B).
        ring_homomorphism(r,s) h /\ group_module s G M act
        ==> group_module r G (restrict_scalars h M) act`,
  REWRITE_TAC[group_module; RESTRICT_SCALARS] THEN
  SMT_TAC[MODULE_RESTRICT_SCALARS_GEN;
            MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The augmentation span of a group module does not change under restriction *)
(* of scalars: the differences g.x - x are stable under the scalars of the   *)
(* larger ring, so their span over the smaller ring is a submodule over the  *)
(* larger one.                                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_AUGMENTATION_SPAN_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (G:K group) (M:B group#(C->B->B)) (act:K->B->B).
        ring_homomorphism(r,s) h /\ group_module s G M act
        ==> group_augmentation_span r G (restrict_scalars h M) act =
            group_augmentation_span s G M act`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:K group`; `V:B group`;
    `e:C->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_augmentation_span; RESTRICT_SCALARS_PAIR; FST] THEN
  ABBREV_TAC
   `X = {group_mul V ((act:K->B->B) g x) (group_inv V x) |g,x|
         g IN group_carrier G /\ x IN group_carrier V}` THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier G /\ x IN group_carrier V
           ==> group_mul V ((act:K->B->B) g x) (group_inv V x) IN X) /\
    (!y. y IN X
         ==> ?g x. g IN group_carrier G /\ x IN group_carrier V /\
                   y = group_mul V ((act:K->B->B) g x) (group_inv V x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:B->bool) SUBSET group_carrier V` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (V:B group,(\a. (e:C->B->B) ((h:A->C) a)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_RESTRICT_SCALARS]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                   `(V:B group,e:C->B->B)`; `X:B->bool`]
      MODULE_SPAN_RESTRICT_SCALARS_SUBSET) THEN
    ASM_REWRITE_TAC[RESTRICT_SCALARS_PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(SET_RULE
     `(x:B->bool) SUBSET t ==> c INTER x SUBSET t`) THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,(\a. (e:C->B->B) ((h:A->C) a)))`;
                 `X:B->bool`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `V:B group`; `\a. (e:C->B->B) ((h:A->C) a)`; `X:B->bool`;
    `{y | y IN group_carrier V /\
          (e:C->B->B) c y IN
          module_span r (V,(\a. e ((h:A->C) a))) X}`]
   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`V:B group`; `\a. (e:C->B->B) ((h:A->C) a)`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
    EXISTS_TAC `s:C ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?g x. g IN group_carrier G /\ x IN group_carrier V /\
          z = group_mul V ((act:K->B->B) g x) (group_inv V x)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:K` (X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN
   `(e:C->B->B) c (group_mul V ((act:K->B->B) g x) (group_inv V x)) =
    group_mul V (act g (e c x)) (group_inv V (e c x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP MODULE_SMUL_MUL (ASSUME `module s (V:B group,e:C->B->B)`);
      MATCH_MP MODULE_SMUL_INV (ASSUME `module s (V:B group,e:C->B->B)`)];
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MODULE_SMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Fractions with a fixed denominator d in the localization of a module M:   *)
(* the fraction c/1 of the ring takes x/d to (c x)/d; x |-> x/d is a         *)
(* homomorphism of groups; and its value on a finite sum (statements and     *)
(* proofs as in FLT/releffresidual.ml).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALIZATION_SMUL_FRACTIONATE_LOCALEQUIV = prove
 (`!r s (M:B group#(A->B->B)) c x d.
        ring_multsys r s /\ module r M /\ c IN ring_carrier r /\
        x IN group_carrier(FST M) /\ d IN s
        ==> SND(module_localization r s M) (ring_fractionate r s c)
                (module_localequiv r s M (x,d)) =
            module_localequiv r s M (SND M c x,d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_fractionate] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `ring_1 r:A`; `x:B`; `d:A`] o
             last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[ring_multsys]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
  ASM_SMT_TAC[ring_multsys; SUBSET]);;

let MODULE_LOCALEQUIV_GROUP_HOMOMORPHISM = prove
 (`!r s (M:B group#(A->B->B)) d.
        ring_multsys r s /\ module r M /\ d IN s
        ==> group_homomorphism (FST M,FST(module_localization r s M))
              (\x. module_localequiv r s M (x,d))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`; `d:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_LOCALEQUIV_IN_CARRIER THEN ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (G:B group) (e d x) (e (d:A) y) IN group_carrier G /\
    group_mul G x y IN group_carrier G /\ ring_mul r d d IN (s:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; MODULE_SMUL; ring_multsys]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
                (ASSUME `module r (G:B group,e:A->B->B)`);
               MATCH_MP MODULE_SMUL_MUL
                (ASSUME `module r (G:B group,e:A->B->B)`)]);;

let MODULE_LOCALEQUIV_GROUP_SUM = prove
 (`!r s (M:B group#(A->B->B)) d k (y:I->B).
        ring_multsys r s /\ module r M /\ d IN s /\ FINITE k /\
        (!i. i IN k ==> y i IN group_carrier(FST M))
        ==> group_sum (FST(module_localization r s M)) k
              (\i. module_localequiv r s M (y i,d)) =
            module_localequiv r s M (group_sum (FST M) k y,d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B))) /\
                abelian_group(FST(module_localization r s
                                   (M:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_IMP_ABELIAN_GROUP);
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `FST(module_localization r s (M:B group#(A->B->B)))`;
                     `SND(module_localization r s (M:B group#(A->B->B)))`]
        MODULE_IMP_ABELIAN_GROUP)] THEN
    ASM_SIMP_TAC[PAIR; MODULE_MODULE_LOCALIZATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                 `FST(module_localization r s (M:B group#(A->B->B)))`;
                 `\x. module_localequiv r s (M:B group#(A->B->B)) (x,d)`;
                 `k:I->bool`; `y:I->B`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_GROUP_HOMOMORPHISM; FINITE_RESTRICT] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Torsion-freeness passes to localizations: let M be a module over r that   *)
(* is torsion-free over a ring r0 through a homomorphism h from r0 to r.     *)
(* Then every localization of M is torsion-free over r0.                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_TORSION_LOCALIZATION_RESTRICT_SCALARS = prove
 (`!(r0:D ring) r s (h:D->A) (M:B group#(A->B->B)).
        ring_homomorphism (r0,r) h /\ ring_multsys r s /\ module r M /\
        module_torsion r0 (restrict_scalars h M) = {group_id(FST M)}
        ==> module_torsion r0
             (restrict_scalars (ring_fractionate r s o h)
               (module_localization r s M)) =
            {group_id(FST(module_localization r s M))}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r0:D ring`; `r:A ring`; `s:A->bool`; `h:D->A`; `V:B group`;
    `e:A->B->B`] THEN
  REWRITE_TAC[restrict_scalars; module_torsion; FST; SND; o_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM; IN_SING] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  SUBGOAL_THEN
   `module (ring_localization r s)
           (module_localization r s (V:B group,e:A->B->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r0 ==> (h:D->A) a IN ring_carrier r`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `w:B#A->bool` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `a:D` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `d:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC)))) THEN
    SUBGOAL_THEN `(e:A->B->B) (h (a:D)) x IN group_carrier V`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_fractionate")) (concl th))) THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_SMUL_FRACTIONATE_LOCALEQUIV;
                 MODULE_LOCALEQUIV_EQ_0; FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC I [GSYM th]) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    EXISTS_TAC `a:D` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) t (e (h (a:D)) x)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
      (ASSUME `module r (V:B group,e:A->B->B)`))] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_id V:B` o check
     (is_iff o snd o dest_forall o concl)) THEN
    REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:D` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `FST(module_localization r s (V:B group,e:A->B->B))`;
      `SND(module_localization r s (V:B group,e:A->B->B))`]
     MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The localization of a group module is a group module over the localized   *)
(* ring, the group acting by the localized maps.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_LOCALIZATION = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
        ring_multsys r s /\ group_module r G M act
        ==> group_module (ring_localization r s) G
             (module_localization r s M)
             (\g. module_localization_map r s M M (act g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism r (M:B group#(A->B->B),M) ((act:K->B->B) g)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism (ring_localization r s)
             (module_localization r s (M:B group#(A->B->B)),
              module_localization r s M)
             (module_localization_map r s M M ((act:K->B->B) g)) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> module_localization_map r s M M (act g)
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s M (act g x,a))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_LOCALIZATION_MAP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `w:B#A->bool` THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_ID];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`; `w:B#A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a fraction x/a in the localization of a module of a finite    *)
(* group is the fraction (norm x)/a.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_NORM_LOCALEQUIV = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (act:K->B->B) x a.
        ring_multsys r s /\ group_module r G M act /\
        FINITE(group_carrier G) /\
        x IN group_carrier(FST M) /\ a IN s
        ==> group_module_norm G (module_localization r s M)
             (\g. module_localization_map r s M M (act g))
             (module_localequiv r s M (x,a)) =
            module_localequiv r s M (group_module_norm G M act x,a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism r (M:B group#(A->B->B),M) ((act:K->B->B) g)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  REWRITE_TAC[group_module_norm] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(module_localization r s (M:B group#(A->B->B))))
      (group_carrier (G:K group))
      (\g. module_localequiv r s M ((act:K->B->B) g x,a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                   `M:B group#(A->B->B)`; `(act:K->B->B) g`]
      MODULE_LOCALIZATION_MAP) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `a:A`;
                   `group_carrier(G:K group)`; `\g. (act:K->B->B) g x`]
      MODULE_LOCALEQUIV_GROUP_SUM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o BETA_RULE)]]);;

(* ------------------------------------------------------------------------- *)
(* Invariants of a localization of a module of a finite group: an invariant  *)
(* fraction can be written with an invariant numerator (multiply by a common *)
(* element of the multiplicative system that kills the finitely many         *)
(* differences g.x - x).                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_LOCALIZATION_INVARIANT_NUMERATOR = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (act:K->B->B) z.
        ring_multsys r s /\ group_module r G M act /\
        FINITE(group_carrier G) /\
        z IN group_carrier(FST(module_localization r s M)) /\
        (!g. g IN group_carrier G
             ==> module_localization_map r s M M (act g) z = z)
        ==> ?x a. x IN group_carrier(FST M) /\ a IN s /\
                  z = module_localequiv r s M (x,a) /\
                  !g. g IN group_carrier G ==> act g x = x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:K group`; `V:B group`; `e:A->B->B`;
    `act:K->B->B`; `z:B#A->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
              ((act:K->B->B) g)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(V:B group,e:A->B->B)`;
                 `z:B#A->bool`] MODULE_LOCALIZATION_ELEMENT) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `a0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ?u. u IN s /\ (e:A->B->B) u ((act:K->B->B) g x0) = e u x0`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(V:B group,e:A->B->B)`;
                   `(V:B group,e:A->B->B)`; `(act:K->B->B) g`]
      MODULE_LOCALIZATION_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x0:B`; `a0:A`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[FST] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(V:B group,e:A->B->B)`;
                   `x0:B`; `a0:A`; `(act:K->B->B) g x0`; `a0:A`]
      MODULE_LOCALEQUIV_EQUIV) THEN
    ASM_SIMP_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[module_localequiv; FST; SND] THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul r u a0:A` THEN ASM_SMT_TAC[RING_MULTSYS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
    `\(u:A) (g:K). g IN group_carrier G
                   ==> (e:A->B->B) u ((act:K->B->B) g x0) = e u x0`;
    `group_carrier(G:K group)`] RING_MULTSYS_FINITE_COMMON) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `g:K`] THEN STRIP_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
      (ASSUME `module r (V:B group,e:A->B->B)`)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ (a0:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) t x0 IN group_carrier V` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(e:A->B->B) t x0`; `ring_mul r t a0:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS];
    MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r t a0:A = ring_mul r a0 t` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
      (ASSUME `module r (V:B group,e:A->B->B)`)];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Norms in a localization. Let a finite group G act on the module M and let *)
(* tr : M -> N and i : N -> M be homomorphisms with norm = i o tr (N plays   *)
(* the invariants, tr the trace and i the inclusion). Then on the            *)
(* localizations the norm is the localized i after the localized tr          *)
(* (GROUP_MODULE_LOCALIZATION_NORM_COMPOSE); if i is injective, an element   *)
(* of norm zero has localized trace zero (.._NORM_KERNEL); and if an element *)
(* c of the multiplicative system carries the invariants of M into the image *)
(* of i and the localized trace is onto, every invariant of the localization *)
(* is a norm (.._INVARIANT_NORM).                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_LOCALIZATION_NORM_COMPOSE = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (tr:B->C) (i:C->B) w.
        ring_multsys r s /\ group_module r G M act /\
        FINITE(group_carrier G) /\ module r N /\
        module_homomorphism r (M,N) tr /\ module_homomorphism r (N,M) i /\
        (!x. x IN group_carrier(FST M)
             ==> group_module_norm G M act x = i (tr x)) /\
        w IN group_carrier(FST(module_localization r s M))
        ==> group_module_norm G (module_localization r s M)
             (\g. module_localization_map r s M M (act g)) w =
            module_localization_map r s N M i
             (module_localization_map r s M N tr w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `w:B#A->bool`] MODULE_LOCALIZATION_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  ASM_SIMP_TAC[GROUP_MODULE_NORM_LOCALEQUIV] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `tr:B->C`]
    MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `i:C->B`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(tr:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_LOCALIZATION_NORM_KERNEL = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (tr:B->C) (i:C->B) w.
        ring_multsys r s /\ group_module r G M act /\
        FINITE(group_carrier G) /\ module r N /\
        module_homomorphism r (M,N) tr /\ module_monomorphism r (N,M) i /\
        (!x. x IN group_carrier(FST M)
             ==> group_module_norm G M act x = i (tr x)) /\
        w IN group_carrier(FST(module_localization r s M)) /\
        group_module_norm G (module_localization r s M)
          (\g. module_localization_map r s M M (act g)) w =
        group_id(FST(module_localization r s M))
        ==> module_localization_map r s M N tr w =
            group_id(FST(module_localization r s N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `module_homomorphism r (N:C group#(A->C->C),M:B group#(A->B->B))
      (i:C->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_MONOMORPHISM_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `G:K group`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `act:K->B->B`;
    `tr:B->C`; `i:C->B`; `w:B#A->bool`]
    GROUP_MODULE_LOCALIZATION_NORM_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_module_norm")) (lhs(concl th)) &&
    not(is_forall(concl th)))) THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `i:C->B`]
    MODULE_LOCALIZATION_MAP_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[MODULE_MONOMORPHISM_GEN]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `tr:B->C`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_localization_map r s (N:C group#(A->C->C))
       (M:B group#(A->B->B)) (i:C->B)`]
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SIMP_TAC[group_homomorphism]);;

let GROUP_MODULE_LOCALIZATION_INVARIANT_NORM = prove
 (`!r s (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (tr:B->C) (i:C->B) c z.
        ring_multsys r s /\ group_module r G M act /\
        FINITE(group_carrier G) /\ module r N /\
        module_homomorphism r (M,N) tr /\ module_homomorphism r (N,M) i /\
        (!x. x IN group_carrier(FST M)
             ==> group_module_norm G M act x = i (tr x)) /\
        c IN s /\
        (!x. x IN group_carrier(FST M) /\
             (!g. g IN group_carrier G ==> act g x = x)
             ==> ?y. y IN group_carrier(FST N) /\ i y = SND M c x) /\
        (!v. v IN group_carrier(FST(module_localization r s N))
             ==> ?m. m IN group_carrier(FST(module_localization r s M)) /\
                     module_localization_map r s M N tr m = v) /\
        z IN group_carrier(FST(module_localization r s M)) /\
        (!g. g IN group_carrier G
             ==> module_localization_map r s M M (act g) z = z)
        ==> ?m. m IN group_carrier(FST(module_localization r s M)) /\
                group_module_norm G (module_localization r s M)
                  (\g. module_localization_map r s M M (act g)) m = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `G:K group`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `z:B#A->bool`]
    GROUP_MODULE_LOCALIZATION_INVARIANT_NUMERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ (a:A) IN ring_carrier r /\
    ring_mul r c a IN s /\ ring_1 r IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `module_localequiv r s (N:C group#(A->C->C)) (y:C,a:A)` o
    check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B#A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `G:K group`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `act:K->B->B`;
    `tr:B->C`; `i:C->B`; `m:B#A->bool`]
    GROUP_MODULE_LOCALIZATION_NORM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `i:C->B`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `G:K group`;
    `M:B group#(A->B->B)`; `act:K->B->B`] GROUP_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`; `G:K group`;
    `module_localization r s (M:B group#(A->B->B))`;
    `\g. module_localization_map r s (M:B group#(A->B->B)) M
           ((act:K->B->B) g)`] GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_localequiv r s (ring_1 r:A,c:A)`; `m:B#A->bool`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN DISCH_TAC THEN
  EXISTS_TAC
   `SND(module_localization r s (M:B group#(A->B->B)))
       (ring_localequiv r s (ring_1 r:A,c:A)) m` THEN
  SUBGOAL_THEN
   `module (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SND (M:B group#(A->B->B)) (c:A) (x:B) IN group_carrier(FST M)`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_1 r:A`; `c:A`; `SND (M:B group#(A->B->B)) (c:A) (x:B)`; `a:A`] o
   last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL_GEN
    (ASSUME `module r (M:B group#(A->B->B))`)] THEN
  SUBGOAL_THEN `ring_mul r c a:A = ring_mul r a c` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
    (ASSUME `module r (M:B group#(A->B->B))`)]);;

(* ========================================================================= *)
(* Groups of units modulo L, the Hecke data of Hom(Gamma_H(L),O) and its     *)
(* localization at an eigensystem.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quotient of the units modulo M by the units whose order modulo every  *)
(* v in V is prime to p (cohcarrier_tw_units p M V) is a finite p-group:     *)
(* if the group of units has order p^a m with m prime to p, the p^a-th       *)
(* power of a unit has order dividing m.                                     *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_TW_UNITS_QUOTIENT_PGROUP = prove
 (`!p M (V:num->bool).
        ~(M = 0) /\ prime p /\ (!v. v IN V ==> v divides M)
        ==> FINITE(group_carrier(quotient_group
              (unit_group(integer_mod_ring M)) (cohcarrier_tw_units p M V))) /\
            pgroup {p} (quotient_group
              (unit_group(integer_mod_ring M)) (cohcarrier_tw_units p M V))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring M)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring M)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
    SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p M V normal_subgroup_of
    unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(unit_group(integer_mod_ring M))) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MP_TAC(SPECL [`CARD(group_carrier(unit_group(integer_mod_ring M)))`;
                `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `a = index p (CARD(group_carrier(unit_group(integer_mod_ring M))))` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC PGROUP_QUOTIENT_GROUP_POW_IN THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `((u:int) pow (p EXP a * m) == &1) (mod &M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `u:int`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW; UNIT_GROUP;
                INTEGER_MOD_RING; INT_REM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW] THEN
  SUBGOAL_THEN `(&v:int) divides &M` MP_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `&1:int`)) (concl th))) THEN
  MP_TAC(SPECL [`(u:int) pow (p EXP a)`; `&M:int`] INT_REM_MOD_SELF) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o MATCH_MP
   (ONCE_REWRITE_RULE[SWAP_FORALL_THM] (SPEC `&M:int` INT_CONG_POW))) THEN
  REWRITE_TAC[INT_POW_POW] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Unit groups H in H' modulo L and the quotient H' / H: H is normal in H',  *)
(* the chosen element of a coset lies in it and is a unit of H', and every   *)
(* unit of H' lies in its coset.                                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_DELTA_COSETS = prove
 (`!L (H:int->bool) (H':int->bool).
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H'
        ==> H normal_subgroup_of
              subgroup_generated (unit_group(integer_mod_ring L)) H' /\
            (!c. c IN group_carrier(quotient_group
                   (subgroup_generated (unit_group(integer_mod_ring L)) H')
                   H)
                 ==> CHOICE c IN c /\ c SUBSET H' /\ CHOICE c IN H' /\
                     CHOICE c IN
                     group_carrier(unit_group(integer_mod_ring L))) /\
            (!d. d IN H'
                 ==> right_coset
                       (subgroup_generated (unit_group(integer_mod_ring L))
                         H') H d IN
                     group_carrier(quotient_group
                       (subgroup_generated (unit_group(integer_mod_ring L))
                         H') H) /\
                     d IN right_coset
                           (subgroup_generated
                             (unit_group(integer_mod_ring L)) H') H d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H normal_subgroup_of
    subgroup_generated (unit_group(integer_mod_ring L)) (H':int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group(integer_mod_ring L))
      (H':int->bool)) = H'`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(H':int->bool) SUBSET group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:int->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(integer_mod_ring L)) (H':int->bool)`;
      `H:int->bool`; `c:int->bool`] QUOTIENT_GROUP_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[normal_subgroup_of]]]);;

(* ------------------------------------------------------------------------- *)
(* Hom(Gamma_H(L),O) with its Hecke operators is a module over the           *)
(* polynomial ring in the generators, and the diamonds of the classes of     *)
(* H' / H make it a group module over that ring.                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_DELTA_GROUP_MODULE = prove
 (`!(ro:R ring) L (H:int->bool) (H':int->bool) (S:num->bool).
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H'
        ==> group_module (poly_ring ro (cohcarrier_gens L S))
             (quotient_group
               (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
             (cohcarrier_heckedata_module ro
               (FST(cohcarrier_h1 L H (ring_module ro)),
                SND(cohcarrier_h1 L H (ring_module ro)))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro)))
             (\c. cohcarrier_diamond L H (CHOICE c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    COHCARRIER_DELTA_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
                 `ring_additive_group (ro:R ring)`; `ring_mul (ro:R ring)`]
    QH_COHCARRIER_DELTA_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  REWRITE_TAC[group_module; COHCARRIER_HECKEDATA_MODULE_FST_ALT; FST] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(quotient_group
          (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
        ==> module (poly_ring ro (cohcarrier_gens L S))
             (cohcarrier_heckedata_module ro
               (cohcarrier_h1 L H (ring_module (ro:R ring)))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro))) /\
            module_homomorphism (poly_ring ro (cohcarrier_gens L S))
             (cohcarrier_heckedata_module ro
               (cohcarrier_h1 L H (ring_module ro))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro)),
              cohcarrier_heckedata_module ro
               (cohcarrier_h1 L H (ring_module ro))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro)))
             (cohcarrier_diamond L H (CHOICE c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:int->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H:int->bool`;
      `S:num->bool`;
      `cohcarrier_diamond L H (CHOICE (c:int->bool))
       :(int^2^2->R)->(int^2^2->R)`]
      COHCARRIER_HECKEDATA_H1_MODULE_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g:num+int`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `CHOICE (c:int->bool) IN group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
      `ring_additive_group (ro:R ring)`; `ring_mul (ro:R ring)`;
      `INR (CHOICE (c:int->bool)):num+int`; `g:num+int`; `x:int^2^2->R`]
      COHCARRIER_OP_FAMILY_COMM) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    COHCARRIER_OP_FAMILY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    DISJ2_TAC THEN EXISTS_TAC `CHOICE (c:int->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `group_id(quotient_group
        (subgroup_generated (unit_group(integer_mod_ring L)) H')
        (H:int->bool))`) THEN
    SIMP_TAC[GROUP_ID];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On the localized module the localized diamond of the chosen element of a  *)
(* class of H' / H is multiplication by the diamond variable of any unit of  *)
(* that class.                                                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ML_AT_DELTA_VAR_ACTION = prove
 (`!(ro:R ring) L (H:int->bool) (H':int->bool) (S:num->bool) (k:K ring)
    (alg:R->K) thetabar c d z.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H' /\
        field k /\ ring_homomorphism (ro,k) alg /\
        (!g. g IN cohcarrier_gens L S ==> thetabar g IN ring_carrier k) /\
        c IN group_carrier(quotient_group
              (subgroup_generated (unit_group(integer_mod_ring L)) H') H) /\
        d IN c /\
        z IN group_carrier(FST(cohcarrier_ml_at ro L H S k alg thetabar))
        ==> module_localization_map (poly_ring ro (cohcarrier_gens L S))
             (ring_carrier(poly_ring ro (cohcarrier_gens L S)) DIFF
              cohcarrier_heckedata_mtheta ro (cohcarrier_gens L S) k alg
                thetabar)
             (cohcarrier_heckedata_module ro
               (FST(cohcarrier_h1 L H (ring_module ro)),
                SND(cohcarrier_h1 L H (ring_module ro)))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro)))
             (cohcarrier_heckedata_module ro
               (FST(cohcarrier_h1 L H (ring_module ro)),
                SND(cohcarrier_h1 L H (ring_module ro)))
               (cohcarrier_gens L S)
               (cohcarrier_op_family L H (ring_module ro)))
             (cohcarrier_diamond L H (CHOICE c)) z =
            SND(cohcarrier_ml_at ro L H S k alg thetabar)
             (cohcarrier_ml_at_frac ro L S k alg thetabar
               (poly_var ro (INR d))) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    COHCARRIER_DELTA_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:int) IN group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
     (fun th -> free_in `H':int->bool` (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:int->bool` o check
     (fun th -> is_forall(concl th) &&
                free_in `CHOICE:(int->bool)->int` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] COHCARRIER_ML_AT_DIAMOND_VAR_ACTION) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `ring_additive_group (ro:R ring)`; `ring_mul (ro:R ring)`;
    `c:int->bool`; `d:int`; `x:int^2^2->R`] QH_COHCARRIER_DIAMOND_COSET) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The Hecke data of Hom(Gamma_H(L),V): a module with commuting              *)
(* endomorphisms indexed by the generators.                                  *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_H1_HECKEDATA = prove
 (`!(r:R ring) L (H:int->bool) (S:num->bool) (V:B group) (e:R->B->B).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        module r (V,e)
        ==> module r (FST(cohcarrier_h1 L H (V,e)),
                      SND(cohcarrier_h1 L H (V,e))) /\
            (!g. g IN cohcarrier_gens L S
                 ==> module_homomorphism r
                      ((FST(cohcarrier_h1 L H (V,e)),
                        SND(cohcarrier_h1 L H (V,e))),
                       (FST(cohcarrier_h1 L H (V,e)),
                        SND(cohcarrier_h1 L H (V,e))))
                      (cohcarrier_op_family L H (V,e) g)) /\
            (!g g' x. g IN cohcarrier_gens L S /\
                      g' IN cohcarrier_gens L S /\
                      x IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
                      ==> cohcarrier_op_family L H (V,e) g
                           (cohcarrier_op_family L H (V,e) g' x) =
                          cohcarrier_op_family L H (V,e) g'
                           (cohcarrier_op_family L H (V,e) g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PAIR] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_HOMOMORPHISM THEN
    EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `S:num->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For values thetabar in a field k, the polynomial X_g - a lies outside the *)
(* kernel of the evaluation at thetabar when thetabar g is not the image of  *)
(* a.                                                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_MTHETA_VAR_SUB_CONST = prove
 (`!(r:R ring) (gens:G->bool) (k:K ring) (alg:R->K) thetabar g a.
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        g IN gens /\ a IN ring_carrier r /\ ~(thetabar g = alg a)
        ==> ring_sub (poly_ring r gens) (poly_var r g) (poly_const r a) IN
            ring_carrier(poly_ring r gens) DIFF
            cohcarrier_heckedata_mtheta r gens k alg thetabar`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(alg:R->K) a IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var r (g:G) IN ring_carrier(poly_ring (r:R ring) gens) /\
    poly_const r a IN ring_carrier(poly_ring r (gens:G->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_VAR; POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `gens:G->bool`; `alg:R->K`;
                 `thetabar:G->K`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_DIFF; RING_SUB; cohcarrier_heckedata_mtheta; ring_kernel;
               IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The module of Hecke data in components.                                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_MODULE_ALT = prove
 (`!r (M:B group#(A->B->B)) (gens:G->bool) op.
        cohcarrier_heckedata_module r M gens op =
        (FST M,cohcarrier_heckedata_op_alg_hom r M gens op)`,
  REWRITE_TAC[FORALL_PAIR_THM; cohcarrier_heckedata_module; FST]);;

(* ------------------------------------------------------------------------- *)
(* An element x of Hom(Gamma_H(L),V) that is invariant under the diamonds of *)
(* H' and a prime l not dividing L: T_l x - (l + 1) x is the restriction of  *)
(* an element of Hom(Gamma_H'(L),V) (V torsion-free). In the module          *)
(* structure over the polynomial ring: (X_l - (l + 1)) x is a restriction.   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_INVARIANT_I_DEG = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (S:num->bool) (V:B group)
    (e:R->B->B) l x.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H' /\ module r (V,e) /\ ring_char r = 0 /\
        module_torsion r (V,e) = {group_id V} /\
        prime l /\ ~(l divides L) /\ ~(l IN S) /\
        x IN group_carrier(FST(cohcarrier_h1 L H (V,e))) /\
        (!c. c IN group_carrier(quotient_group
               (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
             ==> cohcarrier_diamond L H (CHOICE c) x = x)
        ==> ?y. y IN group_carrier(FST(cohcarrier_h1 L H' (V,e))) /\
                cohcarrier_i_deg L H 1 y =
                SND(cohcarrier_heckedata_module r
                     (FST(cohcarrier_h1 L H (V,e)),
                      SND(cohcarrier_h1 L H (V,e)))
                     (cohcarrier_gens L S)
                     (cohcarrier_op_family L H (V,e)))
                   (ring_sub (poly_ring r (cohcarrier_gens L S))
                     (poly_var r (INL l))
                     (poly_const r (ring_of_num r (l + 1)))) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cohcarrier_level_le L L H' (H:int->bool) 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_OF_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `V:B group`; `e:R->B->B`; `x:int^2^2->B`]
    QH_COHCARRIER_DELTA_INVARIANT_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    QH_COHCARRIER_DELTA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD(H':int->bool) DIV CARD(H:int->bool) = 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `CARD(H':int->bool) DIV CARD(H:int->bool)`)) THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `l:num`; `V:B group`; `e:R->B->B`; `x:int^2^2->B`]
    COHCARRIER_I_DEG_HECKE_T_SUB_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QH_MODULE_TORSION_FREE_POW_EQ_ID THEN
    MAP_EVERY EXISTS_TAC
     [`r:R ring`; `e:R->B->B`;
      `CARD(H':int->bool) DIV CARD(H:int->bool)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:int^2^2->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
    `V:B group`; `e:R->B->B`] COHCARRIER_H1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(INL l:num+int) IN cohcarrier_gens L S` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    DISJ1_TAC THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`;
    `FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `cohcarrier_gens L S`;
    `cohcarrier_op_family L H (V:B group,e:R->B->B)`]
    MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ASM_REWRITE_TAC[COHCARRIER_HECKEDATA_MODULE_ALT] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`r:R ring`;
    `FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `cohcarrier_gens L S`;
    `cohcarrier_op_family L H (V:B group,e:R->B->B)`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[COHCARRIER_HECKEDATA_MODULE_ALT; SND] THEN
  ASM_SIMP_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM] THEN
  ASM_REWRITE_TAC[RESTRICTION; COHCARRIER_OP_FAMILY] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:R ring`;
    `FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 L H (V:B group,e:R->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The localized module of Hecke data on a torsion-free module is            *)
(* torsion-free over the base ring (through the constants).                  *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_ML_TORSION_FREE = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        module_torsion r (V,e) = {group_id V}
        ==> module_torsion r
             (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
              \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                    (ring_fractionate (poly_ring r gens)
                      (ring_carrier(poly_ring r gens) DIFF
                       cohcarrier_heckedata_mtheta r gens k alg thetabar)
                      (poly_const r a))) =
            {group_id
              (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (gens:G->bool)`;
    `ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
     cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar`;
    `poly_const (r:A ring):A->(G->num)->A`;
    `cohcarrier_heckedata_module r (V:B group,e:A->B->B) (gens:G->bool) op`]
    MODULE_TORSION_LOCALIZATION_RESTRICT_SCALARS) THEN
  REWRITE_TAC[cohcarrier_heckedata_ml; restrict_scalars; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME;
               MODULE_COHCARRIER_HECKEDATA_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[cohcarrier_heckedata_module; FST; SND] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "module_torsion")) (concl th))) THEN
  REWRITE_TAC[module_torsion] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier V` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The localized module of Hom(Gamma_H(L),O) over a complete discrete        *)
(* valuation ring O, as an O-module through the constants: finitely          *)
(* generated, torsion-free, with a finite basis.                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ML_AT_FINITE_FREE_TORSION_FREE = prove
 (`!(ro:R ring) L (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
    thetabar.
        DVR ro /\ noetherian_ring ro /\ local_ring ro /\
        adically_complete ro {a | a IN ring_carrier ro /\ ~ring_unit ro a} /\
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        field k /\ ring_homomorphism (ro,k) alg /\
        IMAGE alg (ring_carrier ro) = ring_carrier k /\
        (!g. g IN cohcarrier_gens L S ==> thetabar g IN ring_carrier k)
        ==> finitely_generated_module ro
             (FST(cohcarrier_ml_at ro L H S k alg thetabar),
              \a. SND(cohcarrier_ml_at ro L H S k alg thetabar)
                   (cohcarrier_ml_at_frac ro L S k alg thetabar
                     (poly_const ro a))) /\
            module_torsion ro
             (FST(cohcarrier_ml_at ro L H S k alg thetabar),
              \a. SND(cohcarrier_ml_at ro L H S k alg thetabar)
                   (cohcarrier_ml_at_frac ro L S k alg thetabar
                     (poly_const ro a))) =
            {group_id(FST(cohcarrier_ml_at ro L H S k alg thetabar))} /\
            ?b. FINITE b /\
                module_basis ro
                 (FST(cohcarrier_ml_at ro L H S k alg thetabar),
                  \a. SND(cohcarrier_ml_at ro L H S k alg thetabar)
                       (cohcarrier_ml_at_frac ro L S k alg thetabar
                         (poly_const ro a))) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID (ro:R ring) /\ integral_domain ro`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
    `ring_additive_group (ro:R ring)`; `ring_mul (ro:R ring)`]
    COHCARRIER_H1_HECKEDATA) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module ro
     (cohcarrier_h1 L H (ring_module (ro:R ring))) /\
    module_torsion ro (cohcarrier_h1 L H (ring_module ro)) =
    {group_id(FST(cohcarrier_h1 L H (ring_module ro)))}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`ro:R ring`; `L:num`;
        `H:int->bool`; `FST(ring_module (ro:R ring))`;
        `SND(ring_module (ro:R ring))`] COHCARRIER_H1_FINITELY_GENERATED)) THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE];
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`ro:R ring`; `L:num`;
        `H:int->bool`; `FST(ring_module (ro:R ring))`;
        `SND(ring_module (ro:R ring))`] COHCARRIER_H1_TORSION)) THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE; QH_RING_MODULE_TORSION_FREE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`;
    `FST(cohcarrier_h1 L H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (ro:R ring)))`;
    `cohcarrier_gens L S`;
    `cohcarrier_op_family L H (ring_module (ro:R ring))`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`;
    `{a | a IN ring_carrier ro /\ ~ring_unit (ro:R ring) a}`]
    COHCARRIER_HECKEDATA_ML_FINITE_FREE) THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`;
      `FST(cohcarrier_h1 L H (ring_module (ro:R ring)))`;
      `SND(cohcarrier_h1 L H (ring_module (ro:R ring)))`]
      PID_TORSION_FREE_FREE) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ro:R ring`;
    `FST(cohcarrier_h1 L H (ring_module (ro:R ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (ro:R ring)))`;
    `cohcarrier_gens L S`;
    `cohcarrier_op_family L H (ring_module (ro:R ring))`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
    COHCARRIER_HECKEDATA_ML_TORSION_FREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Freeness over the group ring. Let O be a complete discrete valuation ring *)
(* of characteristic zero with finite residue field k of characteristic p,   *)
(* and H in H' groups of units modulo L with H' / H a p-group. Let thetabar  *)
(* be an eigensystem with values in k, r >= 5 a prime outside S not dividing *)
(* L with (r - 1) thetabar(T_r) or (r - 1) (r + 1) nonzero in k, and l a     *)
(* prime outside S not dividing L with thetabar(T_l) different from l + 1.   *)
(* Then the localization X of Hom(Gamma_H(L),O) at thetabar has elements b   *)
(* i, i < n, such that the <d> b i, d a class of H' / H, form a basis of X   *)
(* over O.                                                                   *)
(*                                                                           *)
(* Proof. X is a finitely generated torsion-free O-module with a finite      *)
(* basis, and H' / H acts on it through the localized diamonds, which are    *)
(* the multiplications by the diamond variables. By                          *)
(* QH_PGROUP_GROUP_RING_FAMILY_BASIS it is enough that an element of norm    *)
(* zero lies in the augmentation span and that every invariant is a norm.    *)
(* Before localization the norm is i o tr, tr the transfer to                *)
(* Hom(Gamma_H'(L),O) and i the restriction, which is injective. The         *)
(* localized transfer is onto and its kernel is the span of the <d> y - y    *)
(* (COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE): this gives the first by   *)
(* GROUP_MODULE_LOCALIZATION_NORM_KERNEL. The polynomial X_l - (l + 1) lies  *)
(* outside the kernel of thetabar and carries the invariants of              *)
(* Hom(Gamma_H(L),O) into the image of i: this gives the second by           *)
(* GROUP_MODULE_LOCALIZATION_INVARIANT_NORM.                                 *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ML_AT_DELTA_GROUP_RING_BASIS = prove
 (`!(ro:R ring) p L (H:int->bool) (H':int->bool) (S:num->bool) (k:K ring)
    (alg:R->K) thetabar r l.
        DVR ro /\ noetherian_ring ro /\ local_ring ro /\
        adically_complete ro {a | a IN ring_carrier ro /\ ~ring_unit ro a} /\
        ring_char ro = 0 /\
        prime p /\ field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        ring_homomorphism (ro,k) alg /\
        IMAGE alg (ring_carrier ro) = ring_carrier k /\
        (!g. g IN cohcarrier_gens L S ==> thetabar g IN ring_carrier k) /\
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H' /\
        pgroup {p} (quotient_group
          (subgroup_generated (unit_group(integer_mod_ring L)) H') H) /\
        prime r /\ 4 <= r /\ ~(r divides L) /\ ~(r IN S) /\
        (~(ring_mul k (ring_of_num k (r - 1)) (thetabar (INL r)) =
           ring_0 k) \/
         ~(ring_of_num k ((r - 1) * (r + 1)) = ring_0 k)) /\
        prime l /\ ~(l divides L) /\ ~(l IN S) /\
        ~(thetabar (INL l) = ring_of_num k (l + 1))
        ==> ?n b.
              (!i. i < n
                   ==> b i IN group_carrier
                         (FST(cohcarrier_ml_at ro L H S k alg thetabar))) /\
              (!x. x IN group_carrier
                         (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                   ==> ?c. (!i d. i < n /\
                                  d IN group_carrier(quotient_group
                                    (subgroup_generated
                                      (unit_group(integer_mod_ring L)) H') H)
                                  ==> c i d IN ring_carrier ro) /\
                           x = group_sum
                                (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                                {i | i < n}
                                (\i. group_sum
                                  (FST(cohcarrier_ml_at ro L H S k alg
                                         thetabar))
                                  (group_carrier(quotient_group
                                    (subgroup_generated
                                      (unit_group(integer_mod_ring L)) H') H))
                                  (\d. SND(cohcarrier_ml_at ro L H S k alg
                                             thetabar)
                                        (cohcarrier_ml_at_frac ro L S k alg
                                           thetabar (poly_const ro (c i d)))
                                        (SND(cohcarrier_ml_at ro L H S k alg
                                               thetabar)
                                          (cohcarrier_ml_at_frac ro L S k alg
                                             thetabar
                                             (poly_var ro (INR (CHOICE d))))
                                          (b i))))) /\
              (!c. (!i d. i < n /\
                          d IN group_carrier(quotient_group
                            (subgroup_generated
                              (unit_group(integer_mod_ring L)) H') H)
                          ==> c i d IN ring_carrier ro) /\
                   group_sum
                    (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                    {i | i < n}
                    (\i. group_sum
                      (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                      (group_carrier(quotient_group
                        (subgroup_generated
                          (unit_group(integer_mod_ring L)) H') H))
                      (\d. SND(cohcarrier_ml_at ro L H S k alg thetabar)
                            (cohcarrier_ml_at_frac ro L S k alg thetabar
                               (poly_const ro (c i d)))
                            (SND(cohcarrier_ml_at ro L H S k alg thetabar)
                              (cohcarrier_ml_at_frac ro L S k alg thetabar
                                 (poly_var ro (INR (CHOICE d))))
                              (b i)))) =
                   group_id(FST(cohcarrier_ml_at ro L H S k alg thetabar))
                   ==> !i d. i < n /\
                             d IN group_carrier(quotient_group
                               (subgroup_generated
                                 (unit_group(integer_mod_ring L)) H') H)
                             ==> c i d = ring_0 ro)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(integer_mod_ring L)) (H:int->bool) H' = H'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`; `H':int->bool`;
                   `H:int->bool`] GROUP_SETMUL_LSUBSET_EQ) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_IMP_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `H':int->bool`; `r:num`; `S:num->bool`; `k:K ring`; `alg:R->K`;
    `thetabar:num+int->K`] COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi") (LABEL_TAC "ker")) THEN
  SUBGOAL_THEN `PID (ro:R ring) /\ integral_domain ro`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_level_le L L H' (H:int->bool) 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_OF_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    COHCARRIER_DELTA_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    QH_COHCARRIER_DELTA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac;
              cohcarrier_heckedata_ml] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_ml_at; cohcarrier_ml_at_frac;
    cohcarrier_ml_at_ring; cohcarrier_heckedata_ml]) THEN
  ABBREV_TAC `P0 = poly_ring (ro:R ring) (cohcarrier_gens L S)` THEN
  ABBREV_TAC
   `s0 = ring_carrier (P0:((num+int->num)->R) ring) DIFF
         cohcarrier_heckedata_mtheta ro (cohcarrier_gens L S) (k:K ring)
           (alg:R->K) thetabar` THEN
  ABBREV_TAC
   `MH = cohcarrier_heckedata_module (ro:R ring)
          (cohcarrier_h1 L H (ring_module ro)) (cohcarrier_gens L S)
          (cohcarrier_op_family L H (ring_module ro))` THEN
  ABBREV_TAC
   `MH' = cohcarrier_heckedata_module (ro:R ring)
           (cohcarrier_h1 L H' (ring_module ro)) (cohcarrier_gens L S)
           (cohcarrier_op_family L H' (ring_module ro))` THEN
  ABBREV_TAC
   `G = quotient_group
         (subgroup_generated (unit_group(integer_mod_ring L)) H')
         (H:int->bool)` THEN
  SUBGOAL_THEN `ring_multsys (P0:((num+int->num)->R) ring) s0`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s0"; "P0"] THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(cohcarrier_h1 L H (ring_module (ro:R ring))) =
    FST(MH:(int^2^2->R)group#
           (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)) /\
    FST(cohcarrier_h1 L H' (ring_module (ro:R ring))) =
    FST(MH':(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["MH"; "MH'"] THEN
    REWRITE_TAC[COHCARRIER_HECKEDATA_MODULE_FST_ALT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `S:num->bool`] COHCARRIER_HECKEDATA_DELTA_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `S:num->bool`] COHCARRIER_J_DEG_ONE_H1_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `S:num->bool`;
    `cohcarrier_j_deg L H' L H 1 (ring_module (ro:R ring))`]
    COHCARRIER_HECKEDATA_H1_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `S:num->bool`] COHCARRIER_I_DEG_ONE_H1_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H':int->bool`; `H:int->bool`;
    `S:num->bool`;
    `cohcarrier_i_deg L H 1:(int^2^2->R)->(int^2^2->R)`]
    COHCARRIER_HECKEDATA_H1_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(MH:(int^2^2->R)group#
                              (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))
        ==> group_module_norm G MH (\c. cohcarrier_diamond L H (CHOICE c)) x =
            cohcarrier_i_deg L H 1
             (cohcarrier_j_deg L H' L H 1 (ring_module (ro:R ring)) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `FST(ring_module (ro:R ring))`; `SND(ring_module (ro:R ring))`;
      `x:int^2^2->R`] QH_COHCARRIER_DELTA_NORM_I_DEG_J_DEG) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; group_module_norm];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism P0
     (MH':(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R),
      MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))
     (cohcarrier_i_deg L H 1)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
    SUBGOAL_THEN
     `group_monomorphism
       (FST(MH':(int^2^2->R)group#
               (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)),
        FST(MH:(int^2^2->R)group#
               (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))
       (cohcarrier_i_deg L H 1)`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]] THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      ALL_TAC] THEN
    X_GEN_TAC `y:int^2^2->R` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `FST(ring_module (ro:R ring))`; `SND(ring_module (ro:R ring))`;
      `y:int^2^2->R`] QH_COHCARRIER_I_DEG_ONE_INJECTIVE_TORSION) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; QH_RING_MODULE_TORSION_FREE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(INL l:num+int) IN cohcarrier_gens L S` ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    DISJ1_TAC THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = ring_sub (P0:((num+int->num)->R) ring) (poly_var ro (INL l))
           (poly_const ro (ring_of_num ro (l + 1)))` THEN
  SUBGOAL_THEN `(c0:(num+int->num)->R) IN s0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `cohcarrier_gens L S`; `k:K ring`;
      `alg:R->K`; `thetabar:num+int->K`; `INL l:num+int`;
      `ring_of_num (ro:R ring) (l + 1)`]
      COHCARRIER_HECKEDATA_MTHETA_VAR_SUB_CONST) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (ro:R ring,k:K ring) alg`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(MH:(int^2^2->R)group#
                           (((num+int->num)->R)->(int^2^2->R)->int^2^2->R))) /\
        (!g. g IN group_carrier G
             ==> cohcarrier_diamond L H (CHOICE g) x = x)
        ==> ?y. y IN group_carrier(FST(MH':(int^2^2->R)group#
                           (((num+int->num)->R)->(int^2^2->R)->int^2^2->R))) /\
                cohcarrier_i_deg L H 1 y = SND MH c0 x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `S:num->bool`; `FST(ring_module (ro:R ring))`;
      `SND(ring_module (ro:R ring))`; `l:num`]
      COHCARRIER_HECKEDATA_INVARIANT_I_DEG) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; QH_RING_MODULE_TORSION_FREE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P0:((num+int->num)->R) ring`;
    `s0:((num+int->num)->R)->bool`; `G:(int->bool)group`;
    `MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R)`;
    `\c:int->bool. cohcarrier_diamond L H (CHOICE c)
                   :(int^2^2->R)->(int^2^2->R)`]
    GROUP_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (ro:R ring,ring_localization (P0:((num+int->num)->R) ring) s0)
      (ring_fractionate P0 s0 o poly_const ro)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P0:((num+int->num)->R) ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
    EXPAND_TAC "P0" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`;
    `ring_localization (P0:((num+int->num)->R) ring) s0`;
    `ring_fractionate (P0:((num+int->num)->R) ring) s0 o poly_const ro`;
    `G:(int->bool)group`;
    `module_localization P0 s0
      (MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))`;
    `\g:int->bool. module_localization_map P0 s0
      (MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))
      MH (cohcarrier_diamond L H (CHOICE g))`]
    GROUP_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[restrict_scalars; o_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`;
    `ring_localization (P0:((num+int->num)->R) ring) s0`;
    `ring_fractionate (P0:((num+int->num)->R) ring) s0 o poly_const ro`;
    `G:(int->bool)group`;
    `module_localization P0 s0
      (MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))`;
    `\g:int->bool. module_localization_map P0 s0
      (MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))
      MH (cohcarrier_diamond L H (CHOICE g))`]
    GROUP_AUGMENTATION_SPAN_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[restrict_scalars; o_THM] THEN
  DISCH_THEN(LABEL_TAC "aug") THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
    COHCARRIER_ML_AT_FINITE_FREE_TORSION_FREE) THEN
  ASM_REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac;
                  cohcarrier_heckedata_ml] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN
     `b0:((int^2^2->R)#((num+int->num)->R)->bool)->bool`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(module_localization P0 s0
          (MH':(int^2^2->R)group#
              (((num+int->num)->R)->(int^2^2->R)->int^2^2->R))))
        ==> ?m. m IN group_carrier(FST(module_localization P0 s0
                  (MH:(int^2^2->R)group#
                      (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))) /\
                module_localization_map P0 s0 MH MH'
                 (cohcarrier_j_deg L H' L H 1 (ring_module (ro:R ring))) m = v`
  (LABEL_TAC "onto") THENL
   [USE_THEN "epi" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(module_localization P0 s0
          (MH:(int^2^2->R)group#
              (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))) /\
        group_module_norm (G:(int->bool)group) (module_localization P0 s0 MH)
          (\g. module_localization_map P0 s0 MH MH
                 (cohcarrier_diamond L H (CHOICE g))) x =
        group_id(FST(module_localization P0 s0 MH))
        ==> x IN group_augmentation_span (ring_localization P0 s0) G
                  (module_localization P0 s0 MH)
                  (\g. module_localization_map P0 s0 MH MH
                         (cohcarrier_diamond L H (CHOICE g)))`
  (LABEL_TAC "dd") THENL
   [X_GEN_TAC `x:(int^2^2->R)#((num+int->num)->R)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`P0:((num+int->num)->R) ring`;
      `s0:((num+int->num)->R)->bool`; `G:(int->bool)group`;
      `MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R)`;
      `MH':(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R)`;
      `\c:int->bool. cohcarrier_diamond L H (CHOICE c)
                     :(int^2^2->R)->(int^2^2->R)`;
      `cohcarrier_j_deg L H' L H 1 (ring_module (ro:R ring))`;
      `cohcarrier_i_deg L H 1:(int^2^2->R)->(int^2^2->R)`;
      `x:(int^2^2->R)#((num+int->num)->R)->bool`]
      GROUP_MODULE_LOCALIZATION_NORM_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ker" (MP_TAC o
      SPEC `x:(int^2^2->R)#((num+int->num)->R)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_augmentation_span] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:((int^2^2->R)#((num+int->num)->R)->bool)->bool) SUBSET t
      ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC
     [`d:int`; `y:(int^2^2->R)#((num+int->num)->R)->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H')
         H (d:int)`;
      `y:(int^2^2->R)#((num+int->num)->R)->bool`] THEN
    ASM_SIMP_TAC[group_div] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `S:num->bool`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`;
      `right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H')
         H (d:int)`;
      `d:int`; `y:(int^2^2->R)#((num+int->num)->R)->bool`]
      COHCARRIER_ML_AT_DELTA_VAR_ACTION) THEN
    ASM_SIMP_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac;
                 cohcarrier_heckedata_ml];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(module_localization P0 s0
          (MH:(int^2^2->R)group#
              (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))) /\
        (!g. g IN group_carrier (G:(int->bool)group)
             ==> module_localization_map P0 s0 MH MH
                   (cohcarrier_diamond L H (CHOICE g)) x = x)
        ==> ?m. m IN group_carrier(FST(module_localization P0 s0 MH)) /\
                group_module_norm G (module_localization P0 s0 MH)
                  (\g. module_localization_map P0 s0 MH MH
                         (cohcarrier_diamond L H (CHOICE g))) m = x`
  (LABEL_TAC "ee") THENL
   [X_GEN_TAC `x:(int^2^2->R)#((num+int->num)->R)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`P0:((num+int->num)->R) ring`;
      `s0:((num+int->num)->R)->bool`; `G:(int->bool)group`;
      `MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R)`;
      `MH':(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R)`;
      `\c:int->bool. cohcarrier_diamond L H (CHOICE c)
                     :(int^2^2->R)->(int^2^2->R)`;
      `cohcarrier_j_deg L H' L H 1 (ring_module (ro:R ring))`;
      `cohcarrier_i_deg L H 1:(int^2^2->R)->(int^2^2->R)`;
      `c0:(num+int->num)->R`;
      `x:(int^2^2->R)#((num+int->num)->R)->bool`]
      GROUP_MODULE_LOCALIZATION_INVARIANT_NORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_map (ro:R ring,k:K ring) alg` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[residue_map; ring_epimorphism] THEN
    ASM_SIMP_TAC[GSYM LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN
    ASM_REWRITE_TAC[ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `k:K ring`; `alg:R->K`; `p:num`]
    QH_RESIDUE_MAP_UNIFORMIZER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. group_module_norm (G:(int->bool)group)
         (FST(module_localization P0 s0
               (MH:(int^2^2->R)group#
                   (((num+int->num)->R)->(int^2^2->R)->int^2^2->R))),
          (\a. SND(module_localization P0 s0 MH)
                (ring_fractionate P0 s0 (poly_const (ro:R ring) a))))
         (\g. module_localization_map P0 s0 MH MH
                (cohcarrier_diamond L H (CHOICE g))) x =
        group_module_norm G (module_localization P0 s0 MH)
         (\g. module_localization_map P0 s0 MH MH
                (cohcarrier_diamond L H (CHOICE g))) x`
  ASSUME_TAC THENL [REWRITE_TAC[group_module_norm; FST]; ALL_TAC] THEN
  ABBREV_TAC
   `nd = module_dimension (ro:R ring)
          (quotient_module
            (FST(module_localization P0 s0
                  (MH:(int^2^2->R)group#
                      (((num+int->num)->R)->(int^2^2->R)->int^2^2->R))),
             (\a. SND(module_localization P0 s0 MH)
                   (ring_fractionate P0 s0 (poly_const ro a))))
            (group_augmentation_span ro (G:(int->bool)group)
              (FST(module_localization P0 s0 MH),
               (\a. SND(module_localization P0 s0 MH)
                     (ring_fractionate P0 s0 (poly_const ro a))))
              (\g. module_localization_map P0 s0 MH MH
                     (cohcarrier_diamond L H (CHOICE g)))))` THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `w:R`; `p:num`; `G:(int->bool)group`;
    `FST(module_localization P0 s0
          (MH:(int^2^2->R)group#
              (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))`;
    `\a. SND(module_localization P0 s0
              (MH:(int^2^2->R)group#
                  (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))
            (ring_fractionate P0 s0 (poly_const (ro:R ring) a))`;
    `\g:int->bool. module_localization_map P0 s0
      (MH:(int^2^2->R)group#(((num+int->num)->R)->(int^2^2->R)->int^2^2->R))
      MH (cohcarrier_diamond L H (CHOICE g))`;
    `b0:((int^2^2->R)#((num+int->num)->R)->bool)->bool`; `nd:num`;
    `G:(int->bool)group`;
    `\d:int->bool. SND(module_localization P0 s0
              (MH:(int^2^2->R)group#
                  (((num+int->num)->R)->(int^2^2->R)->int^2^2->R)))
            (ring_fractionate P0 s0 (poly_var (ro:R ring) (INR (CHOICE d))))`]
   QH_PGROUP_GROUP_RING_FAMILY_BASIS) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `d:int->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `d:int->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:(int^2^2->R)#((num+int->num)->R)->bool` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `S:num->bool`; `k:K ring`; `alg:R->K`; `thetabar:num+int->K`;
      `d:int->bool`; `CHOICE (d:int->bool)`;
      `y:(int^2^2->R)#((num+int->num)->R)->bool`]
      COHCARRIER_ML_AT_DELTA_VAR_ACTION) THEN
    ASM_SIMP_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac;
                 cohcarrier_heckedata_ml];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `b:num->(int^2^2->R)#((num+int->num)->R)->bool`
    (fun th -> MAP_EVERY EXISTS_TAC
      [`nd:num`; `b:num->(int^2^2->R)#((num+int->num)->R)->bool`] THEN
      MP_TAC th)) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From a basis over the group ring to a basis over the base ring: a family  *)
(* b whose translates by the localized diamond operators, one for each coset *)
(* of H in the units mod L, form a basis over the base ring gives finite     *)
(* sets D0 of coset representatives and bs of module elements such that      *)
(* every element is uniquely a sum of the terms (c z . <FST z>) (SND z) over *)
(* D0 CROSS bs with coefficients c z in the base ring.                       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ML_AT_FREE_BASIS_OF_GROUP_RING_BASIS = prove
 (`!(ro:R ring) L (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
    thetabar n b.
        ~(ring_1 ro = ring_0 ro) /\ ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        field k /\ ring_homomorphism (ro,k) alg /\
        (!g. g IN cohcarrier_gens L S ==> thetabar g IN ring_carrier k) /\
        (!i. i < n
             ==> b i IN group_carrier
                   (FST(cohcarrier_ml_at ro L H S k alg thetabar))) /\
        (!x. x IN group_carrier
                   (FST(cohcarrier_ml_at ro L H S k alg thetabar))
             ==> ?c. (!i d. i < n /\
                            d IN group_carrier(quotient_group
                              (unit_group(integer_mod_ring L)) H)
                            ==> c i d IN ring_carrier ro) /\
                     x = group_sum
                          (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                          {i | i < n}
                          (\i. group_sum
                            (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                            (group_carrier(quotient_group
                              (unit_group(integer_mod_ring L)) H))
                            (\d. SND(cohcarrier_ml_at ro L H S k alg
                                       thetabar)
                                  (cohcarrier_ml_at_frac ro L S k alg
                                     thetabar (poly_const ro (c i d)))
                                  (SND(cohcarrier_ml_at ro L H S k alg
                                         thetabar)
                                    (cohcarrier_ml_at_frac ro L S k alg
                                       thetabar
                                       (poly_var ro (INR (CHOICE d))))
                                    (b i))))) /\
        (!c. (!i d. i < n /\
                    d IN group_carrier(quotient_group
                      (unit_group(integer_mod_ring L)) H)
                    ==> c i d IN ring_carrier ro) /\
             group_sum
              (FST(cohcarrier_ml_at ro L H S k alg thetabar))
              {i | i < n}
              (\i. group_sum
                (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                (group_carrier(quotient_group
                  (unit_group(integer_mod_ring L)) H))
                (\d. SND(cohcarrier_ml_at ro L H S k alg thetabar)
                      (cohcarrier_ml_at_frac ro L S k alg thetabar
                         (poly_const ro (c i d)))
                      (SND(cohcarrier_ml_at ro L H S k alg thetabar)
                        (cohcarrier_ml_at_frac ro L S k alg thetabar
                           (poly_var ro (INR (CHOICE d))))
                        (b i)))) =
             group_id(FST(cohcarrier_ml_at ro L H S k alg thetabar))
             ==> !i d. i < n /\
                       d IN group_carrier(quotient_group
                         (unit_group(integer_mod_ring L)) H)
                       ==> c i d = ring_0 ro)
        ==> ?D0 bs.
              FINITE D0 /\ FINITE bs /\
              D0 SUBSET group_carrier(unit_group(integer_mod_ring L)) /\
              (!u. u IN group_carrier(unit_group(integer_mod_ring L))
                   ==> ?!d. d IN D0 /\
                            group_mul (unit_group(integer_mod_ring L)) u
                              (group_inv (unit_group(integer_mod_ring L)) d)
                            IN H) /\
              bs SUBSET group_carrier
                   (FST(cohcarrier_ml_at ro L H S k alg thetabar)) /\
              (!x. x IN group_carrier
                         (FST(cohcarrier_ml_at ro L H S k alg thetabar))
                   ==> ?!c. EXTENSIONAL (D0 CROSS bs) c /\
                            (!z. z IN D0 CROSS bs
                                 ==> c z IN ring_carrier ro) /\
                            x = group_sum
                                 (FST(cohcarrier_ml_at ro L H S k alg
                                        thetabar))
                                 (D0 CROSS bs)
                                 (\z. SND(cohcarrier_ml_at ro L H S k alg
                                            thetabar)
                                       (cohcarrier_ml_at_frac ro L S k alg
                                          thetabar
                                          (poly_mul ro
                                            (poly_const ro (c z))
                                            (poly_var ro (INR (FST z)))))
                                       (SND z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring L)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring L)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
    SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_unit];
    ALL_TAC] THEN
  ABBREV_TAC `U = unit_group(integer_mod_ring L)` THEN
  SUBGOAL_THEN `abelian_group (U:int group)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[ABELIAN_UNIT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(H:int->bool) normal_subgroup_of (U:int group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (U:int group) (H:int->bool)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN group_carrier(quotient_group (U:int group) (H:int->bool))
         ==> CHOICE c IN c /\ CHOICE c IN group_carrier U /\
             right_coset U H (CHOICE c) = c) /\
    (!d. d IN group_carrier (U:int group)
         ==> right_coset U H d IN
             group_carrier(quotient_group U (H:int->bool)) /\
             d IN right_coset U H d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `c:int->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`U:int group`; `H:int->bool`; `c:int->bool`]
        QUOTIENT_GROUP_CHOICE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `d:int` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
        ASM_SMT_TAC[normal_subgroup_of]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`; `S:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
    MODULE_COHCARRIER_ML_AT_GENS) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring ro (cohcarrier_gens L S),
      cohcarrier_ml_at_ring ro L S k alg thetabar)
     (cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_ml_at_ring; cohcarrier_ml_at_frac] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (ro:R ring,cohcarrier_ml_at_ring ro L S (k:K ring) alg thetabar)
     (\a. cohcarrier_ml_at_frac ro L S k alg thetabar (poly_const ro a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`;
      `poly_ring (ro:R ring) (cohcarrier_gens L S)`;
      `cohcarrier_ml_at_ring (ro:R ring) L S (k:K ring) alg thetabar`;
      `poly_const (ro:R ring):R->(num+int->num)->R`;
      `cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`;
    `cohcarrier_ml_at_ring (ro:R ring) L S (k:K ring) alg thetabar`;
    `\a:R. cohcarrier_ml_at_frac ro L S (k:K ring) alg thetabar
             (poly_const ro a)`;
    `FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)`;
    `SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)`]
    MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier ro
         ==> cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar
               (poly_const ro a) IN
             ring_carrier(cohcarrier_ml_at_ring ro L S k alg thetabar)) /\
    (!d. d IN group_carrier (U:int group)
         ==> cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar
               (poly_var ro (INR d)) IN
             ring_carrier(cohcarrier_ml_at_ring ro L S k alg thetabar)) /\
    (!a d. a IN ring_carrier ro /\ d IN group_carrier (U:int group)
           ==> cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar
                 (poly_mul ro (poly_const ro a) (poly_var ro (INR d))) =
               ring_mul (cohcarrier_ml_at_ring ro L S k alg thetabar)
                 (cohcarrier_ml_at_frac ro L S k alg thetabar
                   (poly_const ro a))
                 (cohcarrier_ml_at_frac ro L S k alg thetabar
                   (poly_var ro (INR d))))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(!a. a IN ring_carrier ro
           ==> poly_const (ro:R ring) a IN
               ring_carrier(poly_ring ro (cohcarrier_gens L S))) /\
      (!d. d IN group_carrier (U:int group)
           ==> poly_var (ro:R ring) (INR d) IN
               ring_carrier(poly_ring ro (cohcarrier_gens L S)))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POLY_CONST; POLY_VAR; cohcarrier_gens; IN_UNION;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (ro:R ring) (cohcarrier_gens L S)`;
      `cohcarrier_ml_at_ring (ro:R ring) L S (k:K ring) alg thetabar`;
      `cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[el 5 (CONJUNCTS POLY_RING)] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(poly_ring ro (cohcarrier_gens L S))
          ==> cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar x
              IN ring_carrier(cohcarrier_ml_at_ring ro L S k alg thetabar)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism
         (poly_ring ro (cohcarrier_gens L S),
          cohcarrier_ml_at_ring ro L S k alg thetabar)
         (cohcarrier_ml_at_frac (ro:R ring) L S (k:K ring) alg thetabar)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d v. c IN group_carrier(quotient_group (U:int group) (H:int->bool)) /\
            d IN c /\
            v IN group_carrier
                  (FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg
                         thetabar))
            ==> SND(cohcarrier_ml_at ro L H S k alg thetabar)
                 (cohcarrier_ml_at_frac ro L S k alg thetabar
                   (poly_var ro (INR (CHOICE c)))) v =
                SND(cohcarrier_ml_at ro L H S k alg thetabar)
                 (cohcarrier_ml_at_frac ro L S k alg thetabar
                   (poly_var ro (INR d))) v`
  (LABEL_TAC "vc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`;
      `group_carrier (U:int group)`; `S:num->bool`; `k:K ring`; `alg:R->K`;
      `thetabar:num+int->K`; `c:int->bool`; `d:int`;
      `v:(int^2^2->R)#((num+int->num)->R)->bool`]
      COHCARRIER_ML_AT_DELTA_VAR_ACTION) THEN
    MP_TAC(ISPECL [`ro:R ring`; `L:num`; `H:int->bool`;
      `group_carrier (U:int group)`; `S:num->bool`; `k:K ring`; `alg:R->K`;
      `thetabar:num+int->K`; `c:int->bool`; `CHOICE (c:int->bool)`;
      `v:(int^2^2->R)#((num+int->num)->R)->bool`]
      COHCARRIER_ML_AT_DELTA_VAR_ACTION) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; CARRIER_SUBGROUP_OF;
                 SUBGROUP_OF_IMP_SUBSET] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d v. d IN group_carrier (U:int group) /\
          v IN group_carrier
                (FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg
                       thetabar))
          ==> SND(cohcarrier_ml_at ro L H S k alg thetabar)
               (cohcarrier_ml_at_frac ro L S k alg thetabar
                 (poly_var ro (INR d))) v IN
              group_carrier(FST(cohcarrier_ml_at ro L H S k alg thetabar))`
  (LABEL_TAC "cl") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "cohcarrier_ml_at_ring")) (concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "module"
       with Failure _ -> false))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `D0 = IMAGE (\d:int->bool. @u. u IN group_carrier (U:int group) /\
                                  right_coset U H u = d)
               (group_carrier(quotient_group U (H:int->bool)))` THEN
  MP_TAC(ISPECL [`U:int group`; `quotient_group (U:int group) (H:int->bool)`;
    `right_coset (U:int group) (H:int->bool)`; `group_carrier (U:int group)`;
    `D0:int->bool`] GROUP_HOMOMORPHISM_SECTION_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; SUBSET_REFL] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_KERNEL_RIGHT_COSET] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`D0:int->bool`;
    `IMAGE (b:num->(int^2^2->R)#((num+int->num)->R)->bool) {i | i < n}`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!d. d IN D0 ==> d IN group_carrier (U:int group)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j j'. j < n /\ j' < n /\
           (b:num->(int^2^2->R)#((num+int->num)->R)->bool) j = b j'
           ==> j = j'`
  (LABEL_TAC "inj") THENL
   [MP_TAC(ISPECL
     [`ro:R ring`;
      `FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)`;
      `\a:R. SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
               (cohcarrier_ml_at_frac ro L S k alg thetabar
                 (poly_const ro a))`;
      `quotient_group (U:int group) (H:int->bool)`;
      `\(d:int->bool) (v:(int^2^2->R)#((num+int->num)->R)->bool).
          SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
           (cohcarrier_ml_at_frac ro L S k alg thetabar
             (poly_var ro (INR (CHOICE d)))) v`;
      `n:num`;
      `b:num->(int^2^2->R)#((num+int->num)->R)->bool`]
     MODULE_DOUBLE_FAMILY_INJECTIVE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:(int^2^2->R)#((num+int->num)->R)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC COHCARRIER_ML_AT_DIAMOND_VAR_OF_MEM THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN MATCH_MP_TAC CHOICE_DEF THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`;
    `FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)`;
    `\a:R. SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
             (cohcarrier_ml_at_frac ro L S k alg thetabar
               (poly_const ro a))`;
    `FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)`;
    `\x:(int^2^2->R)#((num+int->num)->R)->bool. x`;
    `group_carrier
      (FST(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar))`;
    `{i:num | i < n}`;
    `group_carrier(quotient_group (U:int group) (H:int->bool))`;
    `\(j:num) (d:int->bool).
        SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
         (cohcarrier_ml_at_frac ro L S k alg thetabar
           (poly_var ro (INR (CHOICE d)))) (b j)`;
    `D0:int->bool`;
    `right_coset (U:int group) (H:int->bool)`;
    `b:num->(int^2^2->R)#((num+int->num)->R)->bool`;
    `\(a:R) (d0:int) (v:(int^2^2->R)#((num+int->num)->R)->bool).
        SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
         (cohcarrier_ml_at_frac ro L S k alg thetabar
           (poly_mul ro (poly_const ro a) (poly_var ro (INR d0)))) v`]
   MODULE_DOUBLE_FAMILY_BASIS_TRANSPORT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REMOVE_THEN "inj" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; FINITE_NUMSEG_LT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      MESON_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:R`; `j:num`; `d0:int`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(d0:int) IN group_carrier (U:int group)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND(cohcarrier_ml_at (ro:R ring) L H S (k:K ring) alg thetabar)
         (cohcarrier_ml_at_frac ro L S k alg thetabar
           (poly_mul ro (poly_const ro a) (poly_var ro (INR d0))))
         (b (j:num)) =
        SND(cohcarrier_ml_at ro L H S k alg thetabar)
         (cohcarrier_ml_at_frac ro L S k alg thetabar (poly_const ro a))
         (SND(cohcarrier_ml_at ro L H S k alg thetabar)
           (cohcarrier_ml_at_frac ro L S k alg thetabar (poly_var ro (INR d0)))
           (b j))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL_GEN o check
         (fun th -> concl th =
           `module (cohcarrier_ml_at_ring (ro:R ring) L S (k:K ring) alg
                      thetabar)
                   (cohcarrier_ml_at ro L H S k alg thetabar)`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "vc" (MP_TAC o SPECL
       [`right_coset (U:int group) (H:int->bool) d0`; `d0:int`;
        `(b:num->(int^2^2->R)#((num+int->num)->R)->bool) j`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN o check
       (fun th -> concl th =
         `module (cohcarrier_ml_at_ring (ro:R ring) L S (k:K ring) alg
                    thetabar)
                 (cohcarrier_ml_at ro L H S k alg thetabar)`)) THEN
      ASM_SIMP_TAC[] THEN USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Taylor-Wiles levels.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For an absolutely irreducible residual representation rb whose Frobenius  *)
(* traces are the values thetabar(T_l), l outside S, and an eigensystem th   *)
(* that agrees with thetabar at T_l outside a finite set X: there is a prime *)
(* l outside S, congruent to 1 modulo M, with th(T_l) different from l + 1   *)
(* (the argument stands inside a proof of FLT/iatwauxremove.ml).             *)
(* ------------------------------------------------------------------------- *)

let IA_THETA_FROB_NON_EISENSTEIN_PRIME = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (k:K ring) (S:num->bool)
    (thetabar:num+int->K) p M (X:num->bool) (th:num+int->K).
     qbar_setting qb /\
     residual_galois_rep (subfield_generated qb {},qb) I k rb /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
       I k rb /\
     prime p /\ ring_char k = p /\ ~(M = 0) /\ FINITE S /\ FINITE X /\
     ia_theta_frob qb rb k S thetabar /\
     (!l. ~(l IN X) ==> th (INL l) = thetabar (INL l))
     ==> ?l. prime l /\ ~(l IN S) /\ ~(l divides M) /\ (l == 1) (mod M) /\
             ~(th (INL l) = ring_of_num k (l + 1))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `p:num`;
    `M:num`; `S UNION X:num->bool`] GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; FINITE_UNION; IN_UNION;
    DE_MORGAN_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN EXISTS_TAC `l:num` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    (REWRITE_RULE[ia_theta_frob]
      (ASSUME `ia_theta_frob (qb:A ring) rb (k:K ring) S thetabar`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke module at a Taylor-Wiles level L = N * prod Q, localized at the *)
(* eigensystem made from thetabar and the roots al, is free over the group   *)
(* ring of the quotient of the units modulo L by cohcarrier_tw_units p L (Tp *)
(* UNION Q).                                                                 *)
(* ------------------------------------------------------------------------- *)

let IA_TW_FREE_HYP_DISCHARGE = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
      (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
       prime p /\ ~(p = 2) /\ field k /\ FINITE(ring_carrier k) /\
       ring_char k = p /\ ring_homomorphism (r,k) alg /\
       IMAGE alg (ring_carrier r) = ring_carrier k /\
       ia2_ca_hyp r /\ DVR r /\ ring_char r = 0 /\
       ~ring_unit r (ring_of_num r p) /\
       (!g:num+int. thetabar g IN ring_carrier k) /\
       (!d:int. thetabar (INR d) = ring_1 k) /\
       qbar_setting qb /\ FINITE Sg /\ FINITE S /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
         I k rb /\
       (!g. g IN group_carrier(galois_group(subfield_generated qb {},qb)
                                I)
            ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_matrix_trace k (rb g) = ring_add k x y /\
                      ring_matrix_det k (rb g) = ring_mul k x y) /\
       (!u. u subgroup_of
        galois_group(subfield_generated qb {},qb) I /\
            {left_coset (galois_group(subfield_generated qb {},qb) I)
              g u |
             g | g IN group_carrier(galois_group(subfield_generated qb
                                    {},qb) I)}
            HAS_SIZE 2
            ==> absolutely_irreducible_group_module k
                  (subgroup_generated
                     (galois_group(subfield_generated qb {},qb) I) u)
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))
                    /\
       ~(N = 0) /\
       (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
       (!l. prime l /\ l divides N * p
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg) /\
       ia_theta_frob qb rb k S thetabar /\
       (!l. prime l /\ l IN S
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg)
       ==> ia_tw_free_hyp qb rb Sg r p N Tp S k alg thetabar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ia_tw_free_hyp] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `Q:num->bool`; `al:num->K`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `N:num`; `S:num->bool`; `k:K ring`; `thetabar:num+int->K`;
    `n:num`; `Q:num->bool`; `al:num->K`] IA_TW_TRANSFER_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
    `Sg:(A->bool)->bool`; `p:num`; `n:num`; `Q:num->bool`; `N:num`;
    `S:num->bool`] IA_TW_SET_PRIMES_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`; `{}:num->bool`]
    COHCARRIER_TW_LEVEL_NPRODUCT_DIVIDES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EMPTY_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`k:K ring`; `thetabar:num+int->K`; `Q:num->bool`;
    `al:num->K`] IA_TW_THETA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `k:K ring`;
    `S:num->bool`; `thetabar:num+int->K`; `p:num`;
    `cohcarrier_tw_level N Q`; `Q:num->bool`;
    `ia_tw_theta thetabar Q (al:num->K)`]
    IA_THETA_FROB_NON_EISENSTEIN_PRIME) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IA_TW_THETA_INL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)
    subgroup_of unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `p:num`; `cohcarrier_tw_level N Q`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `group_carrier(unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))`;
    `S:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta thetabar Q (al:num->K)`; `rr:num`; `l:num`]
    COHCARRIER_ML_AT_DELTA_GROUP_RING_BASIS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET;
                 SUBGROUP_GENERATED_GROUP_CARRIER;
                 COHCARRIER_TW_UNITS_QUOTIENT_PGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
   `b:num->(int^2^2->R)#((num+int->num)->R)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `S:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta thetabar Q (al:num->K)`; `m:num`;
    `b:num->(int^2^2->R)#((num+int->num)->R)->bool`]
    COHCARRIER_ML_AT_FREE_BASIS_OF_GROUP_RING_BASIS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
    REWRITE_TAC[cohcarrier_tw_free; cohcarrier_tw_free_basis;
                cohcarrier_tw_ml] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]]);;

the_interface := iatwfreedirect_saved_interface;;
type_invention_error := iatwfreedirect_saved_tie;;
