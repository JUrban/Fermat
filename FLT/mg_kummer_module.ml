(* ========================================================================= *)
(* The Kummer extension module of the n-torsion of an abelian group with     *)
(* operators, and its instance for J_0(N).                                   *)
(*                                                                           *)
(* Setting: a group Gg acting by automorphisms on an abelian group J         *)
(* (abelian_group_action Gg J act), a number n, an element z0 of J whose     *)
(* n-th multiple y is fixed by Gg. U is the n-torsion of J. The differences  *)
(* a z0 - z0 are a cocycle of Gg with values in U (the coboundary of z0 in   *)
(* J; it is killed by n because y is fixed), and its extension module is     *)
(*   M = prod_group U (integer_mod_group n),                                 *)
(*   mm a (x,c) = (a x + c (a z0 - z0), c),                                  *)
(* the module of the n-th roots of the multiples of y: ph (x,c) = x + c z0   *)
(* maps M into J with n ph (x,c) = c y.                                      *)
(*                                                                           *)
(*  - KUMMER_EXTENSION_MODULE: M with mm is a group with an action of Gg by  *)
(*    automorphisms; ph is equivariant and the label SND is invariant;       *)
(*    (ph,SND) is one-to-one; the label of a sum and the carry               *)
(*    ph (z + w) - (ph z + ph w) (which is 0 or -y) depend on the labels of  *)
(*    z and w only; an element of Gg that fixes U pointwise and z0 acts      *)
(*    trivially on M. (The action is the cocycle_extension_action of the     *)
(*    coboundary of z0; ABELIAN_GROUP_ACTION_COCYCLE_EXTENSION.)             *)
(*  - JZERO_KUMMER_MODULE: the instance J = J_0(N) over an algebraic closure *)
(*    k of the rationals, Gg the Galois group of k, with its action through  *)
(*    the coefficients: moreover M is finite and the action is of finite     *)
(*    level (the automorphisms that fix a finite set of elements of k act    *)
(*    trivially: the stabilizers of the classes are open).                   *)
(* ========================================================================= *)

let mg_kummer_module_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_torsion_module.ml";;
type_invention_error := mg_kummer_module_saved_tie;;

let mg_kummer_module_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The module in general.                                                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER_EXTENSION_MODULE = prove
 (`!(Gg:K group) (J:V group) (act:K->V->V) n z0 U M mm ph.
        abelian_group_action Gg J act /\
        z0 IN group_carrier J /\
        (!a. a IN group_carrier Gg
             ==> act a (group_pow J z0 n) = group_pow J z0 n) /\
        U = subgroup_generated J
             {z | z IN group_carrier J /\ group_pow J z n = group_id J} /\
        M = prod_group U (integer_mod_group n) /\
        mm = (\a (x,c). group_mul U (act a x)
                          (group_zpow U (group_div J (act a z0) z0) c),c) /\
        ph = (\z. group_mul J (FST z) (group_zpow J z0 (SND z)))
        ==> abelian_group_action Gg M mm /\
            (!z. z IN group_carrier M ==> ph z IN group_carrier J) /\
            (!a z. a IN group_carrier Gg /\ z IN group_carrier M
                   ==> ph (mm a z) = act a (ph z) /\
                       SND (mm a z) = SND z) /\
            (!z z'. z IN group_carrier M /\ z' IN group_carrier M /\
                    ph z = ph z' /\ SND z = SND z'
                    ==> z = z') /\
            (!z1 z2 w1 w2.
                z1 IN group_carrier M /\ z2 IN group_carrier M /\
                w1 IN group_carrier M /\ w2 IN group_carrier M /\
                SND z1 = SND z2 /\ SND w1 = SND w2
                ==> SND (group_mul M z1 w1) = SND (group_mul M z2 w2) /\
                    group_div J (ph (group_mul M z1 w1))
                              (group_mul J (ph z1) (ph w1)) =
                    group_div J (ph (group_mul M z2 w2))
                              (group_mul J (ph z2) (ph w2))) /\
            (!a. a IN group_carrier Gg /\
                 (!x. x IN group_carrier U ==> act a x = x) /\
                 act a z0 = z0
                 ==> !z. z IN group_carrier M ==> mm a z = z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["aga"; "z0"; "yfix"; "eqU"; "eqM"; "eqmm"; "eqph"]
          (map (fun t -> if is_eq(concl t) && is_var(lhs(concl t))
                         then SYM t else t) (CONJUNCTS th)))) THEN
  USE_THEN "aga" (STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  MP_TAC(ISPECL [`Gg:K group`; `J:V group`; `act:K->V->V`; `n:num`]
    GROUP_ACTION_TORSION_SUBGROUP) THEN
  ANTS_TAC THENL
   [USE_THEN "aga" MP_TAC THEN REWRITE_TAC[abelian_group_action];
    ALL_TAC] THEN
  USE_THEN "eqU" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc")
   (CONJUNCTS_THEN2 (LABEL_TAC "uact") (LABEL_TAC "uhom"))) THEN
  SUBGOAL_THEN
   `group_mul U = group_mul (J:V group) /\ group_inv U = group_inv J /\
    group_id U = group_id J /\ group_zpow U = group_zpow J /\
    group_pow U = group_pow J /\ abelian_group U`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "eqU" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GROUP_ZPOW_SUBGROUP_GENERATED;
                GROUP_POW_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:V. x IN group_carrier U
           ==> x IN group_carrier J /\ group_pow J x n = group_id J) /\
    (!x:V. x IN group_carrier J /\ group_pow J x n = group_id J
           ==> x IN group_carrier U)`
  (CONJUNCTS_THEN2 (LABEL_TAC "uin") (LABEL_TAC "uof")) THENL
   [USE_THEN "uc" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]); ALL_TAC] THEN
  REMOVE_THEN "uc" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!x:V. x IN group_carrier U ==> group_pow U x n = group_id U`
  (LABEL_TAC "ukill") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the cocycle: the coboundary of z0 in J; its values lie in U *)
  USE_THEN "aga" (LABEL_TAC "jhom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [abelian_group_action]) THEN
  ABBREV_TAC
   `cz = group_action_coboundary (Gg:K group) (J:V group) act z0` THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier Gg
          ==> cz a = group_div (J:V group) (act a z0) z0`
  (LABEL_TAC "czv") THENL
   [EXPAND_TAC "cz" THEN SIMP_TAC[GROUP_ACTION_COBOUNDARY]; ALL_TAC] THEN
  SUBGOAL_THEN `(cz:K->V) IN group_action_cocycles Gg J act`
  (LABEL_TAC "czJ") THENL
   [EXPAND_TAC "cz" THEN MATCH_MP_TAC GROUP_ACTION_COBOUNDARY_IN_COCYCLES THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier Gg ==> (cz:K->V) a IN group_carrier U`
  (LABEL_TAC "czU") THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:K->V->V) a z0 IN group_carrier J` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "uof" MATCH_MP_TAC THEN
    USE_THEN "czv" (fun th -> ASM_SIMP_TAC[th; GROUP_DIV]) THEN
    REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_ZPOW] THEN
    REWRITE_TAC[CONJUNCT1 GROUP_ZPOW_POW] THEN
    SUBGOAL_THEN
     `group_pow J ((act:K->V->V) a z0) n = group_pow J z0 n`
    SUBST1_TAC THENL
     [USE_THEN "jhom" (MP_TAC o SPEC `a:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`z0:V`; `n:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "yfix" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cz:K->V) IN group_action_cocycles Gg U act`
  (LABEL_TAC "czc") THENL
   [USE_THEN "eqU" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`Gg:K group`; `J:V group`; `act:K->V->V`;
      `{z:V | z IN group_carrier J /\ group_pow J z n = group_id J}`;
      `cz:K->V`] GROUP_ACTION_COCYCLES_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_LOWER_ORDER_ALT THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "uin" MATCH_MP_TAC THEN
    USE_THEN "czU" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the extension module of the cocycle; mm is its action on Gg *)
  MP_TAC(ISPECL
   [`Gg:K group`; `U:V group`; `act:K->V->V`; `cz:K->V`; `n:num`]
   ABELIAN_GROUP_ACTION_COCYCLE_EXTENSION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[abelian_group_action] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "eqM" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "cea") THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier Gg
          ==> (mm:K->V#int->V#int) a = cocycle_extension_action U act cz a`
  (LABEL_TAC "mmc") THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "eqmm" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; cocycle_extension_action] THEN
    USE_THEN "czv" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "cea" (fun cea -> CONJ_TAC THENL
   [MP_TAC cea THEN REWRITE_TAC[abelian_group_action; group_action] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL];
    ALL_TAC]) THEN
  (* the other clauses, on pairs *)
  REMOVE_THEN "mmc" (K ALL_TAC) THEN
  REMOVE_THEN "eqM" (SUBST_ALL_TAC o SYM) THEN
  REMOVE_THEN "eqmm" (SUBST_ALL_TAC o SYM) THEN
  REMOVE_THEN "eqph" (SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP;
              FST; SND; PAIR_EQ] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `c:int`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_ZPOW];
    MAP_EVERY X_GEN_TAC [`a:K`; `x:V`; `c:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier J /\ (act:K->V->V) a z0 IN group_carrier J /\
      group_zpow J z0 c IN group_carrier J`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:K->V->V) a x IN group_carrier J /\
      group_zpow J (act a z0) c IN group_carrier J`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Gg:K group`; `J:V group`; `act:K->V->V`; `a:K`; `z0:V`; `c:int`]
     ABELIAN_GROUP_ACTION_ZPOW) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_ZPOW] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`x1:V`; `c1:int`; `x2:V`; `c2:int`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
     (fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                then SUBST_ALL_TAC th else ASSUME_TAC th)) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RCANCEL_IMP THEN
    MAP_EVERY EXISTS_TAC [`J:V group`; `group_zpow J (z0:V) c2`] THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    MAP_EVERY X_GEN_TAC
     [`x1:V`; `c1:int`; `x2:V`; `c2:int`;
      `y1:V`; `d1:int`; `y2:V`; `d2:int`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
     (fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                then SUBST_ALL_TAC th else ASSUME_TAC th)) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `x1 IN group_carrier (J:V group) /\ x2 IN group_carrier J /\
      y1 IN group_carrier J /\ y2 IN group_carrier J /\
      group_zpow J z0 c2 IN group_carrier J /\
      group_zpow J z0 d2 IN group_carrier J /\
      group_zpow J z0 ((c2 + d2) rem &n) IN group_carrier J`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    X_GEN_TAC `a:K` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `c:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `x IN group_carrier (J:V group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_ZPOW_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The instance for J_0(N) with the action of the Galois group of k over the *)
(* rationals through the coefficients: the module is finite and of finite    *)
(* level.                                                                    *)
(* ------------------------------------------------------------------------- *)

let JZERO_KUMMER_MODULE = prove
 (`!(k:B ring) (h:real->B) N n z0 U M mm ph.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ ~(n = 0) /\
        z0 IN group_carrier(jzero k h N) /\
        (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
              ==> IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                   (group_pow (jzero k h N) z0 n) =
                  group_pow (jzero k h N) z0 n) /\
        U = subgroup_generated (jzero k h N)
             {z | z IN group_carrier(jzero k h N) /\
                  group_pow (jzero k h N) z n = group_id(jzero k h N)} /\
        M = prod_group U (integer_mod_group n) /\
        mm = (\sg (x,c).
                group_mul U
                 (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x)
                 (group_zpow U
                   (group_div (jzero k h N)
                     (IMAGE (frag_extend
                        (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) z0)
                     z0)
                   c),c) /\
        ph = (\z. group_mul (jzero k h N) (FST z)
                    (group_zpow (jzero k h N) z0 (SND z)))
        ==> abelian_group M /\ FINITE(group_carrier M) /\
            group_action (galois_group(rational_field,k) h)
                         (group_carrier M) mm /\
            (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
                  ==> group_homomorphism (M,M) (mm sg)) /\
            (?e. FINITE e /\ e SUBSET ring_carrier k /\
                 !sg. sg IN group_carrier(galois_group(rational_field,k) h) /\
                      (!a. a IN e ==> sg a = a)
                      ==> !z. z IN group_carrier M ==> mm sg z = z) /\
            (!z. z IN group_carrier M
                 ==> ph z IN group_carrier(jzero k h N)) /\
            (!sg z.
                sg IN group_carrier(galois_group(rational_field,k) h) /\
                z IN group_carrier M
                ==> ph (mm sg z) =
                    IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (ph z) /\
                    SND (mm sg z) = SND z) /\
            (!z z'. z IN group_carrier M /\ z' IN group_carrier M /\
                    ph z = ph z' /\ SND z = SND z'
                    ==> z = z') /\
            (!z1 z2 w1 w2.
                z1 IN group_carrier M /\ z2 IN group_carrier M /\
                w1 IN group_carrier M /\ w2 IN group_carrier M /\
                SND z1 = SND z2 /\ SND w1 = SND w2
                ==> SND (group_mul M z1 w1) = SND (group_mul M z2 w2) /\
                    group_div (jzero k h N) (ph (group_mul M z1 w1))
                              (group_mul (jzero k h N) (ph z1) (ph w1)) =
                    group_div (jzero k h N) (ph (group_mul M z2 w2))
                              (group_mul (jzero k h N) (ph z2) (ph w2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ack"; "alg"; "N0"; "n0"; "z0"; "yfix"; "eqU"; "eqM"; "eqmm";
           "eqph"] (CONJUNCTS th))) THEN
  USE_THEN "ack"
   (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `n:num`]
    JZERO_TORSION_GALOIS_MODULE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "eqU" (fun th -> REWRITE_TAC[SYM th]) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ab" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "fin" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "hom" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JZERO_GALOIS_ACTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "gact")] THEN
  (* the general module at the Galois action on the classes *)
  USE_THEN "z0" (fun zth -> USE_THEN "eqU" (fun uth ->
   USE_THEN "eqM" (fun mth -> USE_THEN "eqmm" (fun ath ->
    USE_THEN "eqph" (fun pth ->
     MP_TAC(ISPECL
      [`galois_group(rational_field,k) (h:real->B)`;
       `jzero (k:B ring) (h:real->B) N`;
       `\sg:B->B. IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
       `n:num`; lhand(concl zth); lhs(concl uth); lhs(concl mth);
       lhs(concl ath); lhs(concl pth)]
      KUMMER_EXTENSION_MODULE)))))) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[abelian_group_action] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[abelian_group_action] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["mab"; "mact"; "mhom"; "phJ"; "equ"; "inj"; "carry"; "triv"]
          (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "eqM" SUBST1_TAC THEN
    REWRITE_TAC[FINITE_PROD_GROUP; FINITE_INTEGER_MOD_GROUP] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* finite level: the stabilizers of z0 and of the classes in U are open *)
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `k:B ring`;
    `group_carrier(jzero (k:B ring) (h:real->B) N)`;
    `\sg:B->B. IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
    `(z0:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) INSERT
     group_carrier U`]
    GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC JZERO_IS_OPEN_STABILIZER THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FINITE_INSERT] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "eqU" SUBST1_TAC THEN
        REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))) THEN
  EXISTS_TAC `e:B->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
  USE_THEN "triv" MATCH_MP_TAC THEN
  USE_THEN "fix" (MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_kummer_module_saved_interface;;
type_invention_error := mg_kummer_module_saved_tie;;
