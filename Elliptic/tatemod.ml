(* ========================================================================= *)
(* Tate modules, Lang's theorem, and the isogeny invariance of #E(F_q).      *)
(*                                                                           *)
(* Over an algebraically closed field f:                                     *)
(* - for a prime l other than the characteristic, there are compatible       *)
(*   bases (P m, Q m) of the l^m-torsion E[l^m] (ec_tors) with               *)
(*   l P(m+1) = P m and l Q(m+1) = Q m: the concrete form of                 *)
(*   T_l(E) = Z_l^2 (EC_TATE_BASIS);                                         *)
(* - a Velu isogeny of degree coprime to n is a bijection E[n] -> E/G[n]     *)
(*   (EC_TATE_VELU_ISO);                                                     *)
(* - rational maps E -> E agreeing on the l-power torsion are equal, so      *)
(*   End(E) acts faithfully on T_l(E) (EC_TATE_FAITHFUL).                    *)
(*                                                                           *)
(* For the q-power Frobenius pi(x,y) = (x^q, y^q) (ec_qfrob), q a power of   *)
(* the characteristic and E with coefficients fixed by pi:                   *)
(* - pi is a group automorphism of E(f) with finitely many fixed points      *)
(*   (EC_QFROB_HOM);                                                         *)
(* - Lang's theorem: 1 - pi is surjective on E(f) (EC_LANG);                 *)
(* - a Velu isogeny with a pi-stable kernel commutes with pi, and E and      *)
(*   E/G have the same number of pi-fixed points (VELU_QFROB,                *)
(*   EC_ISOGENY_COUNT);                                                      *)
(* - so over a finite field, E/G has a model over the field with the same    *)
(*   number of points as E (EC_ISOGENY_COUNT_FINITE).                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecdual.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tatemod_iface = !the_interface;;
let ellport_tatemod_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Torsion subgroups and the q-power Frobenius on points.                    *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* The n-torsion E[n] as a set of points.                                   *)

let ec_tors = define
 `ec_tors(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) n =
        {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}`;;

(* The q-power Frobenius on points: (x,y) |-> (x^q,y^q).                    *)

let ec_qfrob = define
 `ec_qfrob (k:A ring) (q:num) (p:(A#A)option) =
        ec_map (\z. ring_pow k z q) p`;;

(* ------------------------------------------------------------------------- *)
(* Bases of the l-power torsion, and Velu isogenies on E[n].                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generalities on torsion sets and powers.                                  *)
(* ------------------------------------------------------------------------- *)

(* E[n] for an arbitrary curve tuple.                                       *)

let TMA_TORS = prove
 (`!(E:A ring#A#A#A#A#A) n.
        ec_tors E n =
        {p | ec_curve E p /\ group_pow (ec_group E) p n = NONE}`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_tors]);;

(* On a nonsingular curve E[n] is the n-torsion set of the group, a         *)
(* subgroup by SUBGROUP_OF_LOWER_ORDER_ALT.                                 *)

let EC_TORS_GROUP_POW = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_tors(f,a1,a2,a3,a4,a6) n =
            {p | p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n =
                 group_id(ec_group(f,a1,a2,a3,a4,a6))}`,
  SIMP_TAC[ec_tors; EC_GROUP_CURVE; IN]);;

let EC_TORS_SUBGROUP = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_tors(f,a1,a2,a3,a4,a6) n subgroup_of
            ec_group(f,a1,a2,a3,a4,a6)`,
  SIMP_TAC[EC_TORS_GROUP_POW; SUBGROUP_OF_LOWER_ORDER_ALT;
           ABELIAN_EC_GROUP]);;

(* Natural powers commute with integer powers.                             *)

let TMA_POW_ZPOW = prove
 (`!G (x:A) m n.
        x IN group_carrier G
        ==> group_pow G (group_zpow G x m) n =
            group_zpow G (group_pow G x n) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN REWRITE_TAC[INT_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Compatible bases of the l-power torsion of an abelian group.              *)
(* ------------------------------------------------------------------------- *)

(* A subgroup H isomorphic to Z/n x Z/n has elements u, v such that        *)
(* a u + b v = 0 (a, b integers) only when n divides a and b.              *)

let TMA_ZBASIS = prove
 (`!G:A group H n.
        H subgroup_of G /\
        subgroup_generated G H isomorphic_group
        prod_group (integer_mod_group n) (integer_mod_group n)
        ==> ?u v. u IN H /\ v IN H /\
                  !a b. group_mul G (group_zpow G u a) (group_zpow G v b) =
                        group_id G
                        ==> &n divides a /\ &n divides b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_group; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:A->int#int` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `(&1 rem &n,&0) IN IMAGE (h:A->int#int)
                      (group_carrier(subgroup_generated G H)) /\
    (&0,&1 rem &n) IN IMAGE (h:A->int#int)
                      (group_carrier(subgroup_generated G H))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP_1R;
                    INTEGER_MOD_GROUP_0];
    ASM_REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `h:A->int#int`) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID th) THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)) THEN
  MP_TAC(ISPEC `subgroup_generated G (H:A->bool)` GROUP_ZPOW) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(h:A->int#int) v`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(h:A->int#int) u`)) THEN
  SIMP_TAC[GROUP_ZPOW_PROD_GROUP; INTEGER_MOD_GROUP_1R;
           INTEGER_MOD_GROUP_0] THEN
  REWRITE_TAC[GROUP_ZPOW_INTEGER_MOD_GROUP; PROD_GROUP;
              INTEGER_MOD_GROUP] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO; INT_ADD_RID; INT_ADD_LID;
              PAIR_EQ; INT_REM_EQ_0]);;

(* Compatible sequences P, Q (l P(m+1) = P m) starting at the identity,    *)
(* with P 1, Q 1 independent mod l: P m, Q m are l^m-torsion and           *)
(* independent mod l^m.                                                    *)

let TMA_LEVEL = prove
 (`!G:A group P Q l.
        abelian_group G /\
        (!m. P m IN group_carrier G /\ Q m IN group_carrier G) /\
        (!m. group_pow G (P(SUC m)) l = P m /\
             group_pow G (Q(SUC m)) l = Q m) /\
        P 0 = group_id G /\ Q 0 = group_id G /\
        (!a b. group_mul G (group_zpow G (P 1) a) (group_zpow G (Q 1) b) =
               group_id G
               ==> &l divides a /\ &l divides b)
        ==> !m. group_pow G (P m) (l EXP m) = group_id G /\
                group_pow G (Q m) (l EXP m) = group_id G /\
                !a b. group_mul G (group_zpow G (P m) a)
                                  (group_zpow G (Q m) b) = group_id G
                      ==> &(l EXP m) divides a /\ &(l EXP m) divides b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one")))))) THEN
  SUBGOAL_THEN
   `!m. group_pow G (P(SUC m)) (l EXP m) = (P:num->A) 1 /\
        group_pow G (Q(SUC m)) (l EXP m) = (Q:num->A) 1`
  (LABEL_TAC "top") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[EXP] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[ONE];
      ASM_SIMP_TAC[EXP; GROUP_POW_MUL]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[EXP; INT_DIVIDES_1; GROUP_POW_ID]; ALL_TAC] THEN
  POP_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[EXP; GROUP_POW_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_THEN(LABEL_TAC "eq") THEN
  USE_THEN "ih" (MP_TAC o SPECL [`a:int`; `b:int`]) THEN ANTS_TAC THENL
   [USE_THEN "eq" (MP_TAC o AP_TERM `\x:A. group_pow G x l`) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_ZPOW; TMA_POW_ZPOW;
                 GROUP_POW_ID];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':int` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `b':int` SUBST_ALL_TAC) o REWRITE_RULE[int_divides]) THEN
  REMOVE_THEN "eq" MP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_POW] THEN
  DISCH_THEN(fun th -> USE_THEN "one" (MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[EXP; GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* Independence with natural exponents from independence with integer     *)
(* exponents.                                                              *)

let TMA_NUM_INDEP = prove
 (`!G:A group x y N.
        x IN group_carrier G /\ y IN group_carrier G /\
        (!a b. group_mul G (group_zpow G x a) (group_zpow G y b) = group_id G
               ==> &N divides a /\ &N divides b)
        ==> !a b c d. a < N /\ b < N /\ c < N /\ d < N /\
                      group_mul G (group_pow G x a) (group_pow G y b) =
                      group_mul G (group_pow G x c) (group_pow G y d)
                      ==> a = c /\ b = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`--(&c) + &a:int`; `&b + --(&d):int`]) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW] THEN
  MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) a`; `group_pow G (y:A) b`;
                 `group_pow G (x:A) c`; `group_pow G (y:A) d`] (GROUP_RULE
   `!G a b c d:A. a IN group_carrier G /\ b IN group_carrier G /\
                  c IN group_carrier G /\ d IN group_carrier G
                  ==> (group_mul G a b = group_mul G c d <=>
                       group_mul G (group_mul G (group_inv G c) a)
                                   (group_mul G b (group_inv G d)) =
                       group_id G)`)) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  REWRITE_TAC[INTEGER_RULE
   `!n a c:int. n divides --c + a <=> (a == c) (mod n)`;
              INTEGER_RULE
   `!n b d:int. n divides b + --d <=> (b == d) (mod n)`] THEN
  REWRITE_TAC[GSYM num_congruent] THEN ASM_MESON_TAC[CONG_IMP_EQ]);;

(* An injective map from [0,N)^2 into a set with N^2 elements is onto.     *)

let TMA_SPAN_COUNT = prove
 (`!(h:num->num->A) N s.
        FINITE s /\ CARD s = N EXP 2 /\
        (!a b. a < N /\ b < N ==> h a b IN s) /\
        (!a b c d. a < N /\ b < N /\ c < N /\ d < N /\ h a b = h c d
                   ==> a = c /\ b = d)
        ==> !r. r IN s <=> ?a b. a < N /\ b < N /\ r = h a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\z. (h:num->num->A) (FST z) (SND z))
          ({a | a < N} CROSS {b | b < N}) = s`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                    IN_ELIM_THM] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
               IN_ELIM_THM; PAIR_EQ] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; EXP_2]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* Powers of an element killed by n are killed by n.                       *)

let TMA_POW_POW_ID = prove
 (`!G (x:A) a n.
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_pow G (group_pow G x a) n = group_id G`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]);;

(* The abstract form of the Tate module bases: an abelian group where      *)
(* multiplication by l is onto, the l^m-torsion has l^(2m) elements and    *)
(* the l-torsion is Z/l x Z/l.                                             *)

let TMA_TATE_ABSTRACT = prove
 (`!G:A group l.
        abelian_group G /\ ~(l = 0) /\
        (!x. x IN group_carrier G
             ==> ?y. y IN group_carrier G /\ group_pow G y l = x) /\
        (!m. FINITE {x | x IN group_carrier G /\
                         group_pow G x (l EXP m) = group_id G} /\
             CARD {x | x IN group_carrier G /\
                       group_pow G x (l EXP m) = group_id G} =
             (l EXP m) EXP 2) /\
        subgroup_generated G
          {x | x IN group_carrier G /\ group_pow G x l = group_id G}
        isomorphic_group
        prod_group (integer_mod_group l) (integer_mod_group l)
        ==> ?P Q. (!m. P m IN group_carrier G /\ Q m IN group_carrier G) /\
                  (!m. group_pow G (P(SUC m)) l = P m /\
                       group_pow G (Q(SUC m)) l = Q m) /\
                  (!m r. r IN {x | x IN group_carrier G /\
                                   group_pow G x (l EXP m) = group_id G} <=>
                         ?a b. a < l EXP m /\ b < l EXP m /\
                               r = group_mul G (group_pow G (P m) a)
                                               (group_pow G (Q m) b)) /\
                  (!m a b c d.
                     a < l EXP m /\ b < l EXP m /\
                     c < l EXP m /\ d < l EXP m /\
                     group_mul G (group_pow G (P m) a) (group_pow G (Q m) b) =
                     group_mul G (group_pow G (P m) c) (group_pow G (Q m) d)
                     ==> a = c /\ b = d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `up:A->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (CONJUNCTS_THEN2 (LABEL_TAC "card") ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_pow G x l = group_id G}
    subgroup_of (G:A group)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN group_carrier G /\ group_pow G x l = group_id G} =
      group_kernel (G,G) (\x:A. group_pow G x l)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_kernel];
      ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL;
                   ABELIAN_GROUP_HOMOMORPHISM_POWERING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `{x | x IN group_carrier (G:A group) /\ group_pow G x l = group_id G}`;
    `l:num`] TMA_ZBASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
    (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`group_id G:A`; `\x:A n:num. if n = 0 then (u:A) else (up:A->A) x`]
   num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`group_id G:A`; `\x:A n:num. if n = 0 then (v:A) else (up:A->A) x`]
   num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P:num->A`; `Q:num->A`] THEN
  SUBGOAL_THEN
   `!m. (P:num->A) m IN group_carrier G /\ (Q:num->A) m IN group_carrier G`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow G ((P:num->A)(SUC m)) l = P m /\
        group_pow G ((Q:num->A)(SUC m)) l = Q m`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) 1 = u /\ (Q:num->A) 1 = v` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `P:num->A`; `Q:num->A`; `l:num`] TMA_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lev") THEN
  SUBGOAL_THEN
   `!m a b c d.
       a < l EXP m /\ b < l EXP m /\ c < l EXP m /\ d < l EXP m /\
       group_mul G (group_pow G ((P:num->A) m) a)
                   (group_pow G ((Q:num->A) m) b) =
       group_mul G (group_pow G (P m) c) (group_pow G (Q m) d)
       ==> a = c /\ b = d`
  (LABEL_TAC "inj") THENL
   [GEN_TAC THEN MATCH_MP_TAC TMA_NUM_INDEP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\a b. group_mul G (group_pow G ((P:num->A) m) a)
                       (group_pow G ((Q:num->A) m) b)`;
    `l EXP m`;
    `{x | x IN group_carrier (G:A group) /\
          group_pow G x (l EXP m) = group_id G}`]
   TMA_SPAN_COUNT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "inj" (K ALL_TAC) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; ABELIAN_GROUP_MUL_POW] THEN
  ASM_SIMP_TAC[TMA_POW_POW_ID; GROUP_MUL_LID; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Bases of E[l^m].                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_BASIS = prove
 (`!f a1 a2 a3 a4 a6:A l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l)
        ==> ?P Q. (!m. ec_curve(f,a1,a2,a3,a4,a6) (P m) /\
                       ec_curve(f,a1,a2,a3,a4,a6) (Q m)) /\
                  (!m. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P(SUC m)) l =
                       P m /\
                       group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q(SUC m)) l =
                       Q m) /\
                  (!m r. r IN ec_tors(f,a1,a2,a3,a4,a6) (l EXP m) <=>
                         ?a b. a < l EXP m /\ b < l EXP m /\
                               r = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                                     (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                                (P m) a)
                                     (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                                (Q m) b)) /\
                  (!m a b c d.
                     a < l EXP m /\ b < l EXP m /\
                     c < l EXP m /\ d < l EXP m /\
                     group_mul (ec_group(f,a1,a2,a3,a4,a6))
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P m) a)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q m) b) =
                     group_mul (ec_group(f,a1,a2,a3,a4,a6))
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P m) c)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q m) d)
                     ==> a = c /\ b = d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `!m. ~(ring_char(f:A ring) divides l EXP m)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0];
      ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) divides l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!n. {x | x IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n =
             group_id(ec_group(f,a1,a2,a3,a4,a6))} =
        ec_tors(f,a1,a2,a3,a4,a6) n`
  (LABEL_TAC "set") THENL
   [ASM_REWRITE_TAC[ec_tors] THEN REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `l:num`]
    TMA_TATE_ABSTRACT) THEN
  USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ec_tors] THEN
    ASM_SIMP_TAC[EC_TORSION_CARD; EC_TORSION_STRUCTURE] THEN
    REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_MUL_SURJECTIVE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* Velu isogenies of degree prime to n are bijective on E[n].                *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism of abelian groups whose kernel K is finite of order       *)
(* prime to n is injective on the n-torsion, hence bijective onto the       *)
(* n-torsion of the target when both are finite of the same size.          *)

let TMA_HOM_TORS_BIJ = prove
 (`!G:A group G':B group h K n.
        abelian_group G /\ group_homomorphism(G,G') h /\
        K subgroup_of G /\ FINITE K /\ coprime(n,CARD K) /\
        (!x. x IN group_carrier G ==> (h x = group_id G' <=> x IN K)) /\
        FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G} /\
        FINITE {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'} /\
        CARD {x | x IN group_carrier G /\ group_pow G x n = group_id G} =
        CARD {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'}
        ==> BIJ h {x | x IN group_carrier G /\ group_pow G x n = group_id G}
                  {y | y IN group_carrier G' /\
                       group_pow G' y n = group_id G'}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ker")
      STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (h:A->B) x IN group_carrier G'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {x | x IN group_carrier G /\
             group_pow G x n = group_id (G:A group)}` THEN
  ABBREV_TAC
   `t = {y | y IN group_carrier G' /\
             group_pow G' y n = group_id (G':B group)}` THEN
  SUBGOAL_THEN `IMAGE (h:A->B) s SUBSET t` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th);
                   MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN s /\ y IN s /\ (h:A->B) x = h y ==> x = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_div G x y IN (K:A->bool)` ASSUME_TAC THENL
     [USE_THEN "ker" (MP_TAC o SPEC `group_div G x y:A`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (K:A->bool)`; `group_div G x y:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `group_pow G (group_div G x y) n = group_id (G:A group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_DIV_ZPOW] THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `group_div G x y:A`; `n:num`;
                   `CARD(K:A->bool)`] GROUP_POW_COPRIME_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`; `h:A->B`]
    SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_REWRITE_TAC[]);;

(* The group-form torsion set, with the carrier written as a set.         *)

let TMA_TORS_IN = prove
 (`!(E:A ring#A#A#A#A#A) n.
        {x | x IN ec_curve E /\ group_pow (ec_group E) x n = NONE} =
        ec_tors E n`,
  REWRITE_TAC[TMA_TORS; IN]);;

let EC_TATE_VELU_ISO = prove
 (`!f a1 a2 a3 a4 a6:A g n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides n) /\ coprime(n,CARD g)
        ==> BIJ (ec_velu_map(f,a1,a2,a3,a4,a6) g)
                (ec_tors(f,a1,a2,a3,a4,a6) n)
                (ec_tors(ec_velu(f,a1,a2,a3,a4,a6) g) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM TMA_TORS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_velu; GSYM TMA_TORS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`;
                 `g:(A#A)option->bool`; `n:num`] TMA_HOM_TORS_BIJ) THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       ASSUME_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    (K ALL_TAC))) THEN
  REWRITE_TAC[TMA_TORS_IN] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN DISCH_TAC THEN
  MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rational maps are determined by their values on the l-power               *)
(* torsion.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The l-power torsion is infinite.                                          *)
(* ------------------------------------------------------------------------- *)

let TMB_CHAR_EXP = prove
 (`!f:A ring l m.
        field f /\ prime l /\ ~(ring_char f = l)
        ==> ~(ring_char f divides l EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
    MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]]);;

let TMB_EXP_BOUND = prove
 (`!l:num n:num. 2 <= l ==> n + 1 < (l EXP (n + 1)) EXP 2`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `2 EXP (n + 1)` THEN
  REWRITE_TAC[LT_POW2_REFL] THEN TRANS_TAC LE_TRANS `l EXP (n + 1)` THEN
  ASM_REWRITE_TAC[EXP_MONO_LE; EXP_2; LE_SQUARE_REFL]);;

let TMB_TORSION_INFINITE = prove
 (`!f a1 a2 a3 a4 a6:A l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l)
        ==> INFINITE {(x,y) | ?m. SOME(x,y) IN
                                  ec_tors(f,a1,a2,a3,a4,a6) (l EXP m)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[INFINITE] THEN
  ABBREV_TAC
   `s = {(x,y) | ?m. SOME(x,y) IN
                     ec_tors(f:A ring,a1,a2,a3,a4,a6) (l EXP m)}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l EXP (CARD(s:A#A->bool) + 1)`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[TMB_CHAR_EXP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num`; `CARD(s:A#A->bool)`] TMB_EXP_BOUND) THEN
  ASM_SIMP_TAC[PRIME_GE_2; NOT_LT] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC LE_TRANS
   `CARD((NONE:(A#A)option) INSERT IMAGE SOME (s:A#A->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
                IN_IMAGE; IN_ELIM_THM; option_DISTINCT; option_INJ;
                UNWIND_THM1] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; ec_tors; IN_ELIM_THM] THEN
    EXISTS_TAC `CARD(s:A#A->bool) + 1` THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `SUC(CARD(IMAGE SOME (s:A#A->bool)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE] THEN ARITH_TAC;
      ASM_SIMP_TAC[CARD_IMAGE_LE; ARITH_RULE `SUC a <= b + 1 <=> a <= b`]]]);;

(* ------------------------------------------------------------------------- *)
(* Functions and points of E(F(E)) agreeing at infinitely many points.       *)
(* ------------------------------------------------------------------------- *)

let TMB_FVAL_EQ = prove
 (`!f a1 a2 a3 a4 a6:A z w s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        INFINITE s /\
        (!x y. (x,y) IN s
               ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                   ec_freg(f,a1,a2,a3,a4,a6) (x,y) z /\
                   ec_freg(f,a1,a2,a3,a4,a6) (x,y) w /\
                   ec_fval(f,a1,a2,a3,a4,a6) (x,y) z =
                   ec_fval(f,a1,a2,a3,a4,a6) (x,y) w)
        ==> z = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `INFINITE(s:A#A->bool)` THEN REWRITE_TAC[INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
             ec_fat(f,a1,a2,a3,a4,a6) (x,y)
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w) (ring_0 f)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `z:ecL`] EC_FREG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `w:ecL`] EC_FREG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `z:ecL`; `w:ecL`;
                 `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x,y) w`;
                 `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x,y) w`] EC_FAT_SUB) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  ASM_SMT_TAC[EC_FAT_IN_CARRIER]);;

let TMB_FSPEC_EQ_CORE = prove
 (`!f a1 a2 a3 a4 a6:A t al be.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) al /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) be /\
        INFINITE t /\
        (!x y. (x,y) IN t
               ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                   ec_fdef(f,a1,a2,a3,a4,a6) (x,y) al /\
                   ec_fdef(f,a1,a2,a3,a4,a6) (x,y) be /\
                   ec_fspec(f,a1,a2,a3,a4,a6) (x,y) al =
                   ec_fspec(f,a1,a2,a3,a4,a6) (x,y) be)
        ==> al = be`,
  let empty_tac =
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
    REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; NOT_IN_EMPTY] in
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_fdef; ec_fspec; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THENL [empty_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u1:ecL`; `v1:ecL`] THEN
  CONJ_TAC THENL [empty_tac; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u2:ecL`; `v2:ecL`] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `u1 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    v1 IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    u2 IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    v2 IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(u1,v1))`;
      `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(u2,v2))`] THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC TMB_FVAL_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `t:A#A->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let TMB_FSPEC_EQ = prove
 (`!f a1 a2 a3 a4 a6:A s al be.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) al /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) be /\
        INFINITE s /\
        (!x y. (x,y) IN s ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))) /\
        (!x y. (x,y) IN s /\
               ec_fdef(f,a1,a2,a3,a4,a6) (x,y) al /\
               ec_fdef(f,a1,a2,a3,a4,a6) (x,y) be
               ==> ec_fspec(f,a1,a2,a3,a4,a6) (x,y) al =
                   ec_fspec(f,a1,a2,a3,a4,a6) (x,y) be)
        ==> al = be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `{(x,y) | (x,y) IN s /\
              ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) al /\
              ec_fdef(f,a1,a2,a3,a4,a6) (x,y) be}`;
    `al:(ecL#ecL)option`; `be:(ecL#ecL)option`] TMB_FSPEC_EQ_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC
   `s DIFF ({(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~ec_fdef(f,a1,a2,a3,a4,a6) (x,y) al} UNION
            {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~ec_fdef(f,a1,a2,a3,a4,a6) (x,y) be})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INFINITE_DIFF_FINITE THEN
    ASM_SIMP_TAC[FINITE_UNION; EC_FDEF_COFINITE];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DIFF; IN_UNION;
                IN_ELIM_PAIR_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_FAITHFUL = prove
 (`!f a1 a2 a3 a4 a6:A l al be.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) al /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) be /\
        (!m x y. SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) (l EXP m) /\
                 ec_fdef(f,a1,a2,a3,a4,a6) (x,y) al /\
                 ec_fdef(f,a1,a2,a3,a4,a6) (x,y) be
                 ==> ec_fspec(f,a1,a2,a3,a4,a6) (x,y) al =
                     ec_fspec(f,a1,a2,a3,a4,a6) (x,y) be)
        ==> al = be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `{(x,y) | ?m. SOME(x,y) IN ec_tors(f:A ring,a1,a2,a3,a4,a6) (l EXP m)}`;
    `al:(ecL#ecL)option`; `be:(ecL#ecL)option`] TMB_FSPEC_EQ) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TMB_TORSION_INFINITE; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius on points, and Lang's theorem.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The q-power map for q = p^r, r >= 1: an automorphism of an algebraically *)
(* closed field of characteristic p, with finitely many fixed points.        *)
(* ------------------------------------------------------------------------- *)

let TMC_QPOW_GE2 = prove
 (`!p r. prime p /\ 1 <= r ==> 2 <= p EXP r`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  TRANS_TAC LE_TRANS `p EXP 1` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[EXP_1];
    REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

let TMC_QPOW_HOM = prove
 (`!(k:B ring) q.
        prime(ring_char k) /\ (?r. q = ring_char k EXP r)
        ==> ring_homomorphism(k,k) (\z. ring_pow k z q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:num` SUBST1_TAC)) THEN
  ASM_SIMP_TAC[GSYM ring_endomorphism; RING_ENDOMORPHISM_FROBENIUS_ITERATE]);;

let TMC_QPOW_AUTO = prove
 (`!f:A ring q.
        algebraically_closed_field f /\ prime(ring_char f) /\
        (?r. 1 <= r /\ q = ring_char f EXP r)
        ==> 2 <= q /\ ring_automorphism f (\z. ring_pow f z q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  ASM_SIMP_TAC[TMC_QPOW_GE2] THEN
  SUBGOAL_THEN
   `ring_automorphism f (\z. ring_pow (f:A ring) z (ring_char f))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_automorphism f (\z. ring_pow (f:A ring) z (ring_char f EXP n))`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN MATCH_MP_TAC RING_AUTOMORPHISM_EQ THENL
   [EXISTS_TAC `\z:A. z` THEN
    SIMP_TAC[RING_AUTOMORPHISM_ID; EXP; RING_POW_1];
    EXISTS_TAC `(\z. ring_pow f z (ring_char f)) o
                (\z. ring_pow (f:A ring) z (ring_char f EXP n))` THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_COMPOSE; o_THM; RING_POW_POW; EXP] THEN
    REWRITE_TAC[MULT_AC]]);;

let TMC_QPOW_FIXED_FINITE = prove
 (`!f:A ring q.
        integral_domain f /\ 2 <= q
        ==> FINITE {z | z IN ring_carrier f /\ ring_pow f z q = z}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `ring_0 f INSERT
    {z:A | z IN ring_carrier f /\ ring_pow f z (q - 1) = ring_1 f}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; ROOTS_OF_UNITY_BOUND;
               ARITH_RULE `2 <= q ==> 1 <= q - 1`] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z = ring_0(f:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[RING_POW; RING_1; RING_MUL_RID] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> SUC(q - 1) = q`]);;

(* ------------------------------------------------------------------------- *)
(* A ring automorphism of f fixing the coefficients is an automorphism of    *)
(* E(f).                                                                     *)
(* ------------------------------------------------------------------------- *)

let TMC_EC_MAP_AUTOMORPHISM = prove
 (`!f a1 a2 a3 a4 a6 (h:A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_automorphism f h /\
        h a1 = a1 /\ h a2 = a2 /\ h a3 = a3 /\ h a4 = a4 /\ h a6 = a6
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6)) (ec_map h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g:A->A) a1 = a1 /\ g a2 = a2 /\ g a3 = a3 /\ g a4 = a4 /\ g a6 = a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(f,f) (h:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_automorphism; group_isomorphism] THEN
  EXISTS_TAC `ec_map (g:A->A)` THEN REWRITE_TAC[GROUP_ISOMORPHISMS] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `h:A->A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `g:A->A`;
                     `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `p:(A#A)option`]
        EC_CURVE_MAP) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
      SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve] THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius on points is an automorphism of E(f) with finitely  *)
(* many fixed points.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_QFROB_HOM = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6)) (ec_qfrob f q) /\
            FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_qfrob f q p = p}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`] TMC_QPOW_AUTO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_qfrob f q = ec_map (\z. ring_pow (f:A ring) z q)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ec_qfrob]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`] TMC_QPOW_FIXED_FINITE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ABBREV_TAC
   `R = {z | z IN ring_carrier f /\ ring_pow (f:A ring) z q = z}` THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME {(x:A,y:A) | x IN R /\ y IN R}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM;
              IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ;
              UNWIND_THM1; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REWRITE_TAC[ec_map; ec_curve; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  EXPAND_TAC "R" THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Group theory for 1 - h: x |-> x h(x)^-1 for an endomorphism h of an       *)
(* abelian group is a homomorphism; its fibres are finite if its kernel is,  *)
(* and it is onto if G is infinite and its image is cofinite.                *)
(* ------------------------------------------------------------------------- *)

let TMC_DIFF_HOM = prove
 (`!G (h:A->A).
        abelian_group G /\ group_homomorphism(G,G) h
        ==> group_homomorphism(G,G) (\x. group_mul G x (group_inv G (h x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. x`; `group_inv G o (h:A->A)`; `G:A group`;
                 `G:A group`] ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `G:A group` THEN
  ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION]);;

let TMC_HOM_FIBRE_FINITE = prove
 (`!G H (k:A->B) y.
        group_homomorphism(G,H) k /\
        FINITE {x | x IN group_carrier G /\ k x = group_id H}
        ==> FINITE {x | x IN group_carrier G /\ k x = y}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `{x | x IN group_carrier G /\ (k:A->B) x = y} = {}` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x1:A` MP_TAC o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\t. group_mul G t (x1:A))
                    {x | x IN group_carrier G /\ (k:A->B) x = group_id H}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `group_div G x (x1:A)` THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    UNDISCH_THEN `(k:A->B) x = y` (SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]]);;

let TMC_GROUP_LANG = prove
 (`!G (h:A->A).
        abelian_group G /\ group_homomorphism(G,G) h /\
        INFINITE(group_carrier G) /\
        FINITE {x | x IN group_carrier G /\
                    ~(?p. p IN group_carrier G /\
                          group_mul G p (group_inv G (h p)) = x)}
        ==> !x. x IN group_carrier G
                ==> ?p. p IN group_carrier G /\
                        group_mul G p (group_inv G (h p)) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\x. ?p. p IN group_carrier G /\
             group_mul G p (group_inv G ((h:A->A) p)) = x`]
   DLD_GROUP_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p1:A` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
     (X_CHOOSE_THEN `p2:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))))) THEN
  EXISTS_TAC `group_mul G p1 (p2:A)` THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->A`] TMC_DIFF_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fibres of 1 - pi on E(f) are finite.                                      *)
(* ------------------------------------------------------------------------- *)

let TMC_GROUP_FIBRE = prove
 (`!G (h:A->A) y.
        abelian_group G /\ group_homomorphism(G,G) h /\
        FINITE {x | x IN group_carrier G /\ h x = x}
        ==> FINITE {x | x IN group_carrier G /\
                        group_mul G x (group_inv G (h x)) = y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`;
                 `\x. group_mul G x (group_inv G ((h:A->A) x))`; `y:A`]
    TMC_HOM_FIBRE_FINITE) THEN
  ASM_SIMP_TAC[TMC_DIFF_HOM] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `(h:A->A) x`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[group_div]);;

let TMC_FIBRE_FINITE_EC = prove
 (`!f a1 a2 a3 a4 a6:A q t.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ec_add(f,a1,a2,a3,a4,a6) p
                          (ec_neg(f,a1,a2,a3,a4,a6) (ec_qfrob f q p)) = t}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_QFROB_HOM) THEN
  POP_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) ASSUME_TAC) THEN
  REWRITE_TAC[group_endomorphism] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `ec_qfrob (f:A ring) q`;
                 `t:(A#A)option`] TMC_GROUP_FIBRE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constants of F(E) under the q-power map, and specializations of constant  *)
(* points and of pi(xi), xi the generic point.                               *)
(* ------------------------------------------------------------------------- *)

let TMC_FCOEFF_POW = prove
 (`!f a1 a2 a3 a4 a6 c:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) n =
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_pow f c n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_POW o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

let TMC_FSPEC_FCONST = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
                   (ec_fconst(f,a1,a2,a3,a4,a6) p) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
                    (ec_fconst(f,a1,a2,a3,a4,a6) p) = p`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fconst; ec_map;
              ec_fdef; ec_fspec] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `e:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (e:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(c,e))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `c:A`] EC_FAT_FCOEFF) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `e:A`] EC_FAT_FCOEFF) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[EC_FAT_FREG]; ASM_MESON_TAC[EC_FAT_FREG];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_FVAL THEN ASM_REWRITE_TAC[]]);;

let TMC_FSPEC_QPOW = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                      (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_qfrob f q (SOME(x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FAT_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `x0:A`; `q:num`] EC_FAT_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `y0:A`; `q:num`] EC_FAT_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ec_generic; ec_map; ec_fdef; ec_fspec; ec_qfrob] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[EC_FAT_FREG];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_FVAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The point alpha = xi - pi(xi) of E over F(E), pi(xi) = (X^q,Y^q): it     *)
(* specializes to P - pi(P) at all but finitely many points P.               *)
(* ------------------------------------------------------------------------- *)

let TMC_ALPHA_SPEC = prove
 (`!f a1 a2 a3 a4 a6:A q al.
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6))
          (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
             (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                     (ec_generic(f,a1,a2,a3,a4,a6)))) = al /\
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) al /\
            FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) al /\
                              ec_fspec(f,a1,a2,a3,a4,a6) (x,y) al =
                              ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                (ec_neg(f,a1,a2,a3,a4,a6)
                                   (ec_qfrob f q (SOME(x,y)))))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_char(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) = ring_char f`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (\z. ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TMC_QPOW_HOM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_generic(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
     (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
             (ec_generic(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\z. ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z q`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`] EC_CURVE_MAP) THEN
    ASM_SIMP_TAC[EC_FCOEFF_IN; TMC_FCOEFF_POW] THEN
    REWRITE_TAC[ec_fcurve] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ec_generic; EC_GENERIC_POINT];
    ALL_TAC] THEN
  ABBREV_TAC
   `pxi = ec_map (\z. ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z q)
                 (ec_generic(f,a1,a2,a3,a4,a6))` THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) pxi)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fcurve] THEN MATCH_MP_TAC EC_CURVE_NEG THEN
    ASM_SIMP_TAC[EC_FCOEFF_IN] THEN ASM_REWRITE_TAC[GSYM ec_fcurve];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_fcurve] THEN MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_SIMP_TAC[EC_FCOEFF_IN] THEN ASM_REWRITE_TAC[GSYM ec_fcurve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_neg(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) pxi`]
    EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] FINITE_PAIR_MONO) THEN
  REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_FSPEC_GENERIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `q:num`] TMC_FSPEC_QPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `pxi:(ecL#ecL)option`] EC_FSPEC_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* alpha is not a constant point (else P - pi(P) would be constant on a      *)
(* cofinite set, against the finiteness of the fibres), so alpha = (u,v)     *)
(* with u not a constant.                                                    *)
(* ------------------------------------------------------------------------- *)

let TMC_COVER_FINITE = prove
 (`!(s:(A#B)option->bool) t u.
        (!x y. s(SOME(x,y)) /\ ~((x,y) IN t) ==> SOME(x,y) IN u)
        ==> FINITE t ==> FINITE u ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME (t:A#B->bool) UNION u` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
              IN_UNION; IN_IMAGE; option_DISTINCT; option_INJ;
              UNWIND_THM1] THEN
  ASM_MESON_TAC[IN]);;

let TMC_ALPHA_NONCONST = prove
 (`!f a1 a2 a3 a4 a6:A q al.
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6))
          (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
             (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                     (ec_generic(f,a1,a2,a3,a4,a6)))) = al /\
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ~(al = ec_fconst(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP TMC_ALPHA_SPEC) THEN
  FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  DISCH_TAC THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_CURVE_INFINITE) THEN
  ASM_REWRITE_TAC[INFINITE] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`; `p:(A#A)option`] TMC_FIBRE_FINITE_EC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    fst(dest_const(rator(concl th))) = "FINITE")) THEN
  MATCH_MP_TAC TMC_COVER_FINITE THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `p:(A#A)option`] TMC_FSPEC_FCONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TMC_ALPHA = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> ?u v. u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                  (!c. c IN ring_carrier f
                       ==> ~(u = ec_fpoly(f,a1,a2,a3,a4,a6)
                                   (poly_const f c))) /\
                  FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                                  ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                                      (SOME(u,v)) /\
                                    ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                                      (SOME(u,v)) =
                                    ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                      (ec_neg(f,a1,a2,a3,a4,a6)
                                         (ec_qfrob f q (SOME(x,y)))))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC th) THEN
  ABBREV_TAC
   `al = ec_add(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
           (ec_generic(f,a1,a2,a3,a4,a6))
           (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6))
              (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                      (ec_generic(f,a1,a2,a3,a4,a6))))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`; `al:(ecL#ecL)option`] TMC_ALPHA_SPEC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`; `al:(ecL#ecL)option`] TMC_ALPHA_NONCONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "nc") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `al:(ecL#ecL)option = NONE` THENL
   [REMOVE_THEN "nc" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
    ASM_REWRITE_TAC[ec_curve; ec_fconst; ec_map];
    ALL_TAC] THEN
  MP_TAC(ISPEC `al:(ecL#ecL)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:ecL`; `v:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:ecL`; `v:ecL`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(strip_comb(concl th)) =
      `ec_curve:(ecL ring#ecL#ecL#ecL#ecL#ecL)->(ecL#ecL)option->bool`)) THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A`; `v:ecL`] ECFTRANS_CONST_POINT) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A nonconstant u takes every value c outside a finite set at a point       *)
(* outside a given finite set (u - c has a pole, hence a zero), so a map d   *)
(* that is specialized from (u,v) is onto outside finitely many x-values.    *)
(* ------------------------------------------------------------------------- *)

let TMC_RING_SUB_SPLIT = prove
 (`!r x y z:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r x z = ring_add r (ring_sub r y z) (ring_sub r x y)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TMC_RING_SUB_EQ = prove
 (`!r x y z:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> (ring_sub r x y = z <=> x = ring_add r y z)`,
  MESON_TAC[RING_EQ_SUB_RADD; RING_ADD_SYM]);;

let TMC_FINITE_SUBSINGLETONS = prove
 (`!(B:A->bool) (P:A->C->bool).
        FINITE B /\ (!p c c'. p IN B /\ P p c /\ P p c' ==> c = c')
        ==> FINITE {c | ?p. p IN B /\ P p c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{c | ?p. p IN B /\ (P:A->C->bool) p c} =
    UNIONS (IMAGE (\p. {c | P p c}) B)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM];
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSINGLETON THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let TMC_FORD_POS_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6:A p u c c'.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!c. c IN ring_carrier f
             ==> ~(u = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        c IN ring_carrier f /\ c' IN ring_carrier f /\
        &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        &0 < ec_ford(f,a1,a2,a3,a4,a6) p
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c')))
        ==> c = c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c') IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_sub f c c')) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f (ring_sub f c c')) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `ring_sub f c (c':A)`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `ring_sub f c (c':A)`] EC_FORD_CONST) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c')) =
    ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_sub f c c')))
      (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
         (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)))`
  SUBST_ALL_TAC THENL
   [USE_THEN "mono" (MP_TAC o SPECL [`c:A`; `c':A`] o BETA_RULE o
      MATCH_MP RING_HOMOMORPHISM_SUB o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TMC_RING_SUB_SPLIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
                    (poly_const f (ring_sub f c c'))`;
                 `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
                    (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))`]
    EC_FORD_ADD_LT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[INT_LT_REFL]);;

let TMC_SURJ_ABSTRACT = prove
 (`!f a1 a2 a3 a4 a6:A (d:(A#A)option->(A#A)option) u v S.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!c. c IN ring_carrier f
             ==> ~(u = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        FINITE S /\
        (!x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~((x,y) IN S)
               ==> ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) /\
                   ec_fspec(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) =
                   d(SOME(x,y))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> ec_curve(f,a1,a2,a3,a4,a6) (d p) /\
                 d(ec_neg(f,a1,a2,a3,a4,a6) p) =
                 ec_neg(f,a1,a2,a3,a4,a6) (d p))
        ==> ?C. FINITE C /\
                !c w. ec_curve(f,a1,a2,a3,a4,a6) (SOME(c,w)) /\ ~(c IN C)
                      ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                              d p = SOME(c,w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["acf"; "c1"; "c2"; "c3"; "c4"; "c6"; "disc"; "u"; "nc"; "fs"; "spec";
    "dd"] (CONJUNCTS th))) THEN
  USE_THEN "acf"
   (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  EXISTS_TAC
   `{c | ?p. p IN NONE INSERT IMAGE SOME (S:A#A->bool) /\
             (ec_curve(f,a1,a2,a3,a4,a6) p /\ c IN ring_carrier f /\
              &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                    (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TMC_FINITE_SUBSINGLETONS THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `c:A`; `c':A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                         `p:(A#A)option`; `u:ecL`] TMC_FORD_POS_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `w:A`] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "notC")) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (w:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(c,w))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) u
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))` THEN
  SUBGOAL_THEN
   `z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?p0. ec_curve(f:A ring,a1,a2,a3,a4,a6) p0 /\
         ec_ford(f,a1,a2,a3,a4,a6) p0 z < &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN
    MATCH_MP_TAC(MESON[] `!P Q. ~(!p:B. P p ==> Q p) ==> ?p. P p /\ ~Q p`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z:ecL`] EC_FORD_CONSTANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c0) IN
      ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "nc" (MP_TAC o SPEC `ring_add f c (c0:A)`) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "mono" (MP_TAC o SPECL [`c:A`; `c0:A`] o BETA_RULE o
      MATCH_MP RING_HOMOMORPHISM_ADD o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:ecL`)) THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `u:ecL`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c0)`]
      TMC_RING_SUB_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:ecL`; `p0:(A#A)option`] VME_FORD_ZERO_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `p:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` SUBST_ALL_TAC))) THENL
   [REMOVE_THEN "notC" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  REMOVE_THEN "notC" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
  ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ;
                  UNWIND_THM1] THEN
  DISCH_TAC THEN
  REMOVE_THEN "spec" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
  ASM_REWRITE_TAC[ec_fdef; ec_fspec] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `u:ecL`] EC_FREG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `c:A`] EC_FAT_FCOEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `u:ecL`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) u`; `c:A`]
    EC_FAT_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `u:ecL`;
                 `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) u`]
    EC_FAT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `z:ecL`;
                 `ring_sub f (ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) u) c`]
    EC_FAT_FORD) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) = `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) u`)) THEN
  ABBREV_TAC `v0 = ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) v` THEN
  REMOVE_THEN "dd" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `(d:(A#A)option->(A#A)option)
                                          (SOME(x0,y0))`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c:A`; `v0:A`; `w:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [EXISTS_TAC `SOME(x0:A,y0:A)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))` THEN
  ASM_SIMP_TAC[EC_CURVE_NEG] THEN
  SUBGOAL_THEN `(v0:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(c,v0))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_0(f:A ring)`)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lang's theorem: 1 - pi is onto E(f).                                      *)
(* ------------------------------------------------------------------------- *)

let TMC_SURJ_SET = prove
 (`!f a1 a2 a3 a4 a6:A (d:(A#A)option->(A#A)option) u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!c. c IN ring_carrier f
             ==> ~(u = ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) /\
                          ec_fspec(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) =
                          d(SOME(x,y)))} /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> ec_curve(f,a1,a2,a3,a4,a6) (d p) /\
                 d(ec_neg(f,a1,a2,a3,a4,a6) p) =
                 ec_neg(f,a1,a2,a3,a4,a6) (d p))
        ==> ?C. FINITE C /\
                !c w. ec_curve(f,a1,a2,a3,a4,a6) (SOME(c,w)) /\ ~(c IN C)
                      ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                              d p = SOME(c,w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TMC_SURJ_ABSTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`u:ecL`; `v:ecL`;
    `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
              ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) /\
                ec_fspec(f,a1,a2,a3,a4,a6) (x,y) (SOME(u,v)) =
                (d:(A#A)option->(A#A)option)(SOME(x,y)))}`] THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM] THEN MESON_TAC[]);;

let TMC_DIFF_FACTS = prove
 (`!G (h:A->A) x.
        abelian_group G /\ group_homomorphism(G,G) h /\ x IN group_carrier G
        ==> group_mul G x (group_inv G (h x)) IN group_carrier G /\
            group_mul G (group_inv G x) (group_inv G (h(group_inv G x))) =
            group_inv G (group_mul G x (group_inv G (h x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->A`] TMC_DIFF_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[]);;

let EC_LANG = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> !r. ec_curve(f,a1,a2,a3,a4,a6) r
                ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                        ec_add(f,a1,a2,a3,a4,a6) p
                          (ec_neg(f,a1,a2,a3,a4,a6) (ec_qfrob f q p)) = r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC th) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL TMC_ALPHA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:ecL` (X_CHOOSE_THEN `v:ecL`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_QFROB_HOM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o
    CONJUNCT1) THEN
  REWRITE_TAC[group_endomorphism] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `\p. ec_add(f:A ring,a1,a2,a3,a4,a6) p
                        (ec_neg(f,a1,a2,a3,a4,a6) (ec_qfrob f q p))`;
                 `u:ecL`; `v:ecL`] TMC_SURJ_SET) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_qfrob (f:A ring) q`; `p:(A#A)option`]
      TMC_DIFF_FACTS) THEN
    ASM_REWRITE_TAC[IN];
    DISCH_THEN(X_CHOOSE_THEN `C:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cof")))] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_qfrob (f:A ring) q`] TMC_GROUP_LANG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN] THEN DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[VME_CURVE_INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE SOME {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        x IN C}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; EC_CURVE_XSET_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `e ==> a /\ ~e ==> c`) THEN
    EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[IN; ec_curve; ec_qfrob; ec_map; ec_neg; ec_add];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `w:A`] THEN
  REWRITE_TAC[IN_IMAGE; option_INJ; UNWIND_THM1; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "cof" (MP_TAC o SPECL [`c:A`; `w:A`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Velu isogenies commute with Frobenius and preserve fixed points.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Counting preimages under a homomorphism with finite kernel, and the       *)
(* abstract count of fixed points.                                           *)
(* ------------------------------------------------------------------------- *)

let TMD_HOM_IN = prove
 (`!G H (h:A->B) x.
        group_homomorphism(G,H) h /\ x IN group_carrier G
        ==> h x IN group_carrier H`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let TMD_FIBRE = prove
 (`!G H (h:A->B) z.
        group_homomorphism(G,H) h /\ z IN group_carrier G
        ==> {x | x IN group_carrier G /\ h x = h z} =
            IMAGE (group_mul G z) (group_kernel(G,H) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  SUBGOAL_THEN `(h:A->B) z IN group_carrier H` ASSUME_TAC THENL
   [ASM_MESON_TAC[TMD_HOM_IN]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; group_kernel] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `group_mul G (group_inv G z) x:A` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID; GROUP_MUL_LINV];
    DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_RID]]);;

let TMD_FIBRE_CARD = prove
 (`!G H (h:A->B) s.
        group_homomorphism(G,H) h /\ FINITE(group_kernel(G,H) h) /\
        FINITE s /\ s SUBSET group_image(G,H) h
        ==> FINITE {x | x IN group_carrier G /\ h x IN s} /\
            CARD {x | x IN group_carrier G /\ h x IN s} =
            CARD(group_kernel(G,H) h) * CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> FINITE {x | x IN group_carrier G /\ (h:A->B) x = y} /\
            CARD {x | x IN group_carrier G /\ h x = y} =
            CARD(group_kernel(G,H) h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?z:A. z IN group_carrier G /\ (h:A->B) z = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET group_image(G,H) (h:A->B)` THEN
      REWRITE_TAC[SUBSET; group_image; IN_IMAGE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `h:A->B`; `z:A`] TMD_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_MESON_TAC[GROUP_MUL_LCANCEL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum {x | x IN group_carrier G /\ (h:A->B) x IN s} (\x. 1)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[CARD_EQ_NSUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `\x:A. 1`;
                 `{x | x IN group_carrier G /\ (h:A->B) x IN s}`]
    NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `h:A->B`; `s:B->bool`]
    GROUP_HOMOMORPHISM_IMAGE_PREIMAGE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `nsum (s:B->bool) (\y. CARD(group_kernel(G,H) (h:A->B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN {x | x IN group_carrier G /\ (h:A->B) x IN s} /\ h x = y} =
      {x | x IN group_carrier G /\ h x = y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; EXTENSION] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[GSYM CARD_EQ_NSUM]];
    ASM_SIMP_TAC[NSUM_CONST] THEN REWRITE_TAC[MULT_SYM]]);;

(* The abstract count: if fi : G -> H is onto with finite kernel K,          *)
(* fi o pg = ph o fi and x |-> x - pg x is onto G, then                      *)
(* {x | x - pg x IN K} = {x | fi x IN Fix(ph)}, and counting both sides      *)
(* gives #Fix(pg) #K = #K #Fix(ph).                                          *)

let TMD_COUNT_CORE = prove
 (`!G H (fi:A->B) (pg:A->A) (ph:B->B).
        abelian_group G /\ group_homomorphism(G,H) fi /\
        FINITE(group_kernel(G,H) fi) /\
        (!y. y IN group_carrier H
             ==> ?x. x IN group_carrier G /\ fi x = y) /\
        group_homomorphism(G,G) pg /\
        (!x. x IN group_carrier G ==> fi(pg x) = ph(fi x)) /\
        (!y. y IN group_carrier G
             ==> ?x. x IN group_carrier G /\
                     group_mul G x (group_inv G (pg x)) = y) /\
        FINITE {x | x IN group_carrier G /\ pg x = x}
        ==> FINITE {y | y IN group_carrier H /\ ph y = y} /\
            CARD {x | x IN group_carrier G /\ pg x = x} =
            CARD {y | y IN group_carrier H /\ ph y = y}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["ab"; "hom"; "fk"; "surj"; "pg"; "comm"; "lang"; "ff"]
    (CONJUNCTS th))) THEN
  ABBREV_TAC `L = \x:A. group_mul G x (group_inv G ((pg:A->A) x))` THEN
  SUBGOAL_THEN `group_homomorphism(G,G) (L:A->A)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    MP_TAC(ISPECL [`\x:A. x`; `\x. group_inv G ((pg:A->A) x)`;
                   `G:A group`; `G:A group`]
      ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    SUBGOAL_THEN `(\x. group_inv G ((pg:A->A) x)) = group_inv G o pg`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(G,G) (L:A->A) = {x | x IN group_carrier G /\ pg x = x}`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `(pg:A->A) x`] GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[TMD_HOM_IN]; ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EQ_SYM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(G,H) (fi:A->B) SUBSET group_image(G,G) (L:A->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_image; IN_IMAGE] THEN
    X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:A) IN group_carrier G` MP_TAC THENL
     [ASM_SMT_TAC[GROUP_KERNEL_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REMOVE_THEN "lang" (MP_TAC o C MATCH_MP th)) THEN
    EXPAND_TAC "L" THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `L:A->A`;
                 `group_kernel(G,H) (fi:A->B)`] TMD_FIBRE_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "c1")) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ (L:A->A) x IN group_kernel(G,H) fi} =
    {x | x IN group_carrier G /\
         (fi:A->B) x IN {y | y IN group_carrier H /\ ph y = y}}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; group_kernel] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(pg:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[TMD_HOM_IN]; ALL_TAC] THEN
    SUBGOAL_THEN `(fi:A->B) x IN group_carrier H /\
                  (ph:B->B) (fi x) IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "comm" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SMT_TAC[TMD_HOM_IN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
    MP_TAC(ISPECL [`H:B group`; `(fi:A->B) x`; `(ph:B->B)((fi:A->B) x)`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[group_div] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EQ_SYM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier H /\ (ph:B->B) y = y} SUBSET
    group_image(G,H) (fi:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_image; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    REMOVE_THEN "surj" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {y | y IN group_carrier H /\ (ph:B->B) y = y}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `H:B group`; `fi:A->B`;
                   `{y | y IN group_carrier H /\ (ph:B->B) y = y}`]
      GROUP_HOMOMORPHISM_IMAGE_PREIMAGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_IMAGE THEN
    UNDISCH_TAC
     `{x | x IN group_carrier G /\ (L:A->A) x IN group_kernel(G,H) fi} =
      {x | x IN group_carrier G /\
           (fi:A->B) x IN {y | y IN group_carrier H /\ ph y = y}}` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `fi:A->B`;
                 `{y | y IN group_carrier H /\ (ph:B->B) y = y}`]
    TMD_FIBRE_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC
   `{x | x IN group_carrier G /\ (L:A->A) x IN group_kernel(G,H) fi} =
    {x | x IN group_carrier G /\
         (fi:A->B) x IN {y | y IN group_carrier H /\ ph y = y}}` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "c1" SUBST1_TAC THEN
  SUBGOAL_THEN `~(CARD(group_kernel(G,H) (fi:A->B)) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP GROUP_KERNEL_NONEMPTY) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  SIMP_TAC[EQ_MULT_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Velu's construction commutes with a ring endomorphism h of f fixing the   *)
(* coefficients whose action on points permutes the finite subgroup g.       *)
(* ------------------------------------------------------------------------- *)

let TMD_IMAGE_PERM = prove
 (`!(p:B->B) s.
        FINITE s /\ (!x. x IN s ==> p x IN s) /\
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> IMAGE p s = s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]);;

(* Pushing h through a finite sum and reindexing along a permutation p.      *)

let TMD_SUM_MAP = prove
 (`!f f' (h:A->C) (p:B->B) s (G:B->A) (G':B->C).
        ring_homomorphism(f,f') h /\ FINITE s /\
        (!q. q IN s ==> p q IN s) /\
        (!q q'. q IN s /\ q' IN s /\ p q = p q' ==> q = q') /\
        (!q. q IN s ==> G q IN ring_carrier f /\ h(G q) = G'(p q))
        ==> h(ring_sum f s G) = ring_sum f' s G'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (p:B->B) s = s` ASSUME_TAC THENL
   [MATCH_MP_TAC TMD_IMAGE_PERM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL [`G:B->A`; `s:B->bool`]
    (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum f' s ((G':B->C) o (p:B->B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f':C ring`; `p:B->B`; `G':B->C`; `s:B->bool`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let TMD_MAP_NONE = prove
 (`!(h:A->B) p. ec_map h p = NONE <=> p = NONE`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_map; option_DISTINCT]);;

(* A coordinate function u commuting with h, at a point of the curve.        *)

let TMD_COORDS_MAP = prove
 (`!f a1 a2 a3 a4 a6 (h:A->A) (u:A#A->A) p.
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> u(x,y) IN ring_carrier f /\ h(u(x,y)) = u(h x,h y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
        ==> u(ec_coords p) IN ring_carrier f /\
            h(u(ec_coords p)) = u(ec_coords(ec_map h p))`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  REWRITE_TAC[ec_curve; ec_coords; ec_map] THEN MESON_TAC[]);;

let TMD_VGXY_HOM = prove
 (`!f f' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(f,f') h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_vgx(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
            h(ec_vgx(f,a1,a2,a3,a4,a6) (x,y)) =
            ec_vgx(f',h a1,h a2,h a3,h a4,h a6) (h x,h y) /\
            ec_vgy(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
            h(ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) =
            ec_vgy(f',h a1,h a2,h a3,h a4,h a6) (h x,h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_vgx; ec_vgy] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []) THEN
      NO_TAC) THEN
  RING_CARRIER_TAC);;

(* h(X_G(p)) = X_G(h p) for p outside g, for a coordinate function u         *)
(* (FST or SND) commuting with h.                                            *)

let TMD_PXY_MAP = prove
 (`!f a1 a2 a3 a4 a6:A (h:A->A) g (u:A#A->A) p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_homomorphism(f,f) h /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> u(x,y) IN ring_carrier f /\ h(u(x,y)) = u(h x,h y)) /\
        (!p r. ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r
               ==> ec_map h (ec_add(f,a1,a2,a3,a4,a6) p r) =
                   ec_add(f,a1,a2,a3,a4,a6) (ec_map h p) (ec_map h r)) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (!q. q IN g ==> ec_map h q IN g) /\
        (!q r. q IN g /\ r IN g ==> (ec_map h q = ec_map h r <=> q = r)) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
        ==> h(ring_add f (u(ec_coords p))
               (ring_sum f (g DELETE NONE)
                 (\q. ring_sub f
                        (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p q)))
                        (u(ec_coords q))))) =
            ring_add f (u(ec_coords(ec_map h p)))
             (ring_sum f (g DELETE NONE)
               (\q. ring_sub f
                      (u(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (ec_map h p) q)))
                      (u(ec_coords q))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["fld"; "c1"; "c2"; "c3"; "c4"; "c6"; "nz"; "hom"; "u"; "add"; "sg";
    "fg"; "gmap"; "ginj"; "cp"; "pg"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "none")
   (CONJUNCTS_THEN2 (LABEL_TAC "gcurve")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "coset") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ~(ec_add(f:A ring,a1,a2,a3,a4,a6) p q = NONE)`
  (LABEL_TAC "pq") THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "pg" MP_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "coset" MATCH_MP_TAC THEN EXISTS_TAC `q:(A#A)option` THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "coset" (K ALL_TAC)] THEN
  SUBGOAL_THEN `~(p:(A#A)option = NONE)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "pg" MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:A->A`; `u:A#A->A`; `p:(A#A)option`] TMD_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "hom" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_ADD th) o
      lhand o snd)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TMD_SUM_MAP THEN EXISTS_TAC `ec_map (h:A->A)` THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; TMD_MAP_NONE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (q:(A#A)option)` ASSUME_TAC THENL
   [USE_THEN "gcurve" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_add(f:A ring,a1,a2,a3,a4,a6) p q = NONE)` ASSUME_TAC THENL
   [USE_THEN "pq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6) (ec_add(f:A ring,a1,a2,a3,a4,a6) p q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:A->A`; `u:A#A->A`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p q`] TMD_COORDS_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `h:A->A`; `u:A#A->A`; `q:(A#A)option`] TMD_COORDS_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  USE_THEN "hom" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]));;

(* Push a ring homomorphism through a ring expression on the left side of    *)
(* the goal, then finish by rewriting with the assumptions.                  *)

let TMD_HOM_TAC (hth:thm) : tactic =
  fun (asl,w) ->
    let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(lhand w)) in
    (TRANS_TAC EQ_TRANS (rand(concl th)) THEN CONJ_TAC THENL
      [MP_TAC(itlist DISCH (hyp th) th) THEN
       REPEAT(ANTS_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC; ALL_TAC]) THEN
       DISCH_THEN ACCEPT_TAC;
       ASM_REWRITE_TAC[]]) (asl,w);;

let TMD_VELU_CORE = prove
 (`!f a1 a2 a3 a4 a6:A (h:A->A) g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_homomorphism(f,f) h /\
        h a1 = a1 /\ h a2 = a2 /\ h a3 = a3 /\ h a4 = a4 /\ h a6 = a6 /\
        group_automorphism (ec_group(f,a1,a2,a3,a4,a6)) (ec_map h) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (!p. p IN g ==> ec_map h p IN g)
        ==> h(ec_velu_a4(f,a1,a2,a3,a4,a6) g) =
            ec_velu_a4(f,a1,a2,a3,a4,a6) g /\
            h(ec_velu_a6(f,a1,a2,a3,a4,a6) g) =
            ec_velu_a6(f,a1,a2,a3,a4,a6) g /\
            !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_map h p) =
                    ec_map h (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p. ec_curve(f,a1,a2,a3,a4,a6) p
         ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_map (h:A->A) p)) /\
    (!p r. ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r
           ==> ec_map h (ec_add(f,a1,a2,a3,a4,a6) p r) =
               ec_add(f,a1,a2,a3,a4,a6) (ec_map h p) (ec_map h r)) /\
    (!p r. ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r
           ==> (ec_map h p = ec_map h r <=> p = r))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_automorphism (ec_group(f,a1,a2,a3,a4,a6))
                   (ec_map (h:A->A))` THEN
    ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM;
                    GROUP_HOMOMORPHISM] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!q r. q IN g /\ r IN g ==> (ec_map (h:A->A) q = ec_map h r <=> q = r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f,a1,a2,a3,a4,a6) p ==> (ec_map (h:A->A) p IN g <=> p IN g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN EQ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`ec_map (h:A->A)`; `g:(A#A)option->bool`]
      TMD_IMAGE_PERM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IMP_CONJ]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (r:(A#A)option)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p:(A#A)option = r` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier f /\ y IN ring_carrier f
          ==> ec_vgx(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
              (h:A->A)(ec_vgx(f,a1,a2,a3,a4,a6) (x,y)) =
              ec_vgx(f,a1,a2,a3,a4,a6) (h x,h y) /\
              ec_vgy(f,a1,a2,a3,a4,a6) (x,y) IN ring_carrier f /\
              h(ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) =
              ec_vgy(f,a1,a2,a3,a4,a6) (h x,h y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `h:A->A`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `x:A`; `y:A`] TMD_VGXY_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->A)(ec_velu_t(f,a1,a2,a3,a4,a6) g) = ec_velu_t(f,a1,a2,a3,a4,a6) g`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_t] THEN MATCH_MP_TAC TMD_SUM_MAP THEN
    EXISTS_TAC `ec_map (h:A->A)` THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; TMD_MAP_NONE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[IMP_CONJ]; ALL_TAC] THEN
    X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
    MATCH_MP_TAC TMD_COORDS_MAP THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->A)(ec_velu_w(f,a1,a2,a3,a4,a6) g) = ec_velu_w(f,a1,a2,a3,a4,a6) g`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_w] THEN MATCH_MP_TAC TMD_SUM_MAP THEN
    EXISTS_TAC `ec_map (h:A->A)` THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; TMD_MAP_NONE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[IMP_CONJ]; ALL_TAC] THEN
    X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `h:A->A`;
      `\c:A#A. ring_sub f (ring_mul f (FST c) (ec_vgx(f,a1,a2,a3,a4,a6) c))
                        (ring_mul f (SND c) (ec_vgy(f,a1,a2,a3,a4,a6) c))`;
      `q:(A#A)option`] TMD_COORDS_MAP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FST; SND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_velu_a4] THEN FIRST_ASSUM(fun th -> TMD_HOM_TAC th);
    REWRITE_TAC[ec_velu_a6] THEN FIRST_ASSUM(fun th -> TMD_HOM_TAC th);
    ALL_TAC] THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:(A#A)option) IN g` THENL
   [ASM_SIMP_TAC[ec_velu_map; ec_map]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_map (h:A->A) p IN g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ec_velu_px; ec_velu_py] THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC TMD_PXY_MAP THEN
  ASM_SIMP_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius.                                                    *)
(* ------------------------------------------------------------------------- *)

let TMD_QFROB_EQ = prove
 (`!(k:A ring) q. ec_qfrob k q = ec_map (\z. ring_pow k z q)`,
  REWRITE_TAC[FUN_EQ_THM; ec_qfrob]);;

let VELU_QFROB = prove
 (`!f a1 a2 a3 a4 a6:A q g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6 /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (!p. p IN g ==> ec_qfrob f q p IN g)
        ==> ring_pow f (ec_velu_a4(f,a1,a2,a3,a4,a6) g) q =
            ec_velu_a4(f,a1,a2,a3,a4,a6) g /\
            ring_pow f (ec_velu_a6(f,a1,a2,a3,a4,a6) g) q =
            ec_velu_a6(f,a1,a2,a3,a4,a6) g /\
            !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_qfrob f q p) =
                    ec_qfrob f q (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL EC_QFROB_HOM) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TMD_QFROB_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(f,f) (\z:A. ring_pow f z q)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` (SUBST1_TAC o CONJUNCT2) o
      check (is_exists o concl)) THEN
    ASM_SIMP_TAC[GSYM ring_endomorphism; RING_ENDOMORPHISM_FROBENIUS_ITERATE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_qfrob]) THEN REWRITE_TAC[ec_qfrob] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `\z:A. ring_pow f z q`; `g:(A#A)option->bool`]
    TMD_VELU_CORE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

let EC_ISOGENY_COUNT = prove
 (`!f a1 a2 a3 a4 a6:A q g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6 /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (!p. p IN g ==> ec_qfrob f q p IN g)
        ==> FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_qfrob f q p = p} /\
            FINITE {p | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) p /\
                        ec_qfrob f q p = p} /\
            CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_qfrob f q p = p} =
            CARD {p | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) p /\
                      ec_qfrob f q p = p}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL EC_QFROB_HOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_QFROB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_LANG) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) <=>
         ec_curve(f,a1,a2,a3,a4,a6) x) /\
    (!x. x IN group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) <=>
         ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) x)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_qfrob (f:A ring) q`; `ec_qfrob (f:A ring) q`]
    TMD_COUNT_CORE) THEN
  ANTS_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC VELU_MAP_HOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `g:(A#A)option->bool` THEN
    ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x:(A#A)option`]
      VELU_MAP_KERNEL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VELU_MAP_SURJECTIVE THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    REWRITE_TAC[group_endomorphism];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Isogenous curves over a finite field have the same number of              *)
(* points.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Package TME: isogenous curves over a finite field have the same number    *)
(* of points.                                                                *)
(*                                                                           *)
(* For a finite field f inside an algebraically closed field k (through h)   *)
(* and q = #f: the elements of k fixed by z |-> z^q are the elements of f    *)
(* (TME_FIXED_FIELD), so the points of E(f) are the q-Frobenius-fixed        *)
(* points of E over k (TME_FROB_POINTS, TME_CARD_FROB_POINTS). For a         *)
(* Frobenius-stable finite subgroup g, E/g is then defined over f, and       *)
(* EC_ISOGENY_COUNT gives #(E/g)(f) = #E(f) (EC_ISOGENY_COUNT_FINITE).       *)
(* ------------------------------------------------------------------------- *)

(* Over a finite field f inside a field k, the fixed points of z |-> z^q     *)
(* (q = #f) are the elements of f.                                           *)

let TME_FIXED_FIELD = prove
 (`!f (k:B ring) (h:A->B) z.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_homomorphism(f,k) h /\
        z IN ring_carrier k /\ ring_pow k z (CARD(ring_carrier f)) = z
        ==> ?c. c IN ring_carrier f /\ h c = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `f:A ring`; `k:B ring`]
    FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_MESON_TAC[]);;

(* A monomorphism h: f -> k moves the curve equation back and forth.         *)

let TME_CURVE_MAP_EQ = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(h x,h y)) <=>
             ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_curve] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) x IN ring_carrier k /\ h y IN ring_carrier k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  FIND_ASSUM (fun th -> REWRITE_TAC[RING_MONOMORPHIC_IMAGE_RULE th
   `ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))`])
   `ring_monomorphism(f,k) (h:A->B)`);;

(* The points of E(f) correspond to the q-Frobenius-fixed points of E over   *)
(* k (q = #f) through h.                                                     *)

let TME_FROB_POINTS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> {p | ec_curve(k,h a1,h a2,h a3,h a4,h a6) p /\
                 ec_qfrob k (CARD(ring_carrier f)) p = p} =
            IMAGE (ec_map h) (ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EXISTS_OPTION_THM;
              EXISTS_PAIR_THM; ec_qfrob; ec_map; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier k /\ (y:B) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (SOME(x,y))` THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `y:B`]
      TME_FIXED_FIELD) THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `x:B`]
      TME_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `u:A`; `v:A`] TME_CURVE_MAP_EQ) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN SUBST1_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier f /\ (v:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(u:A,v))` THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    FIND_ASSUM (fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                                      FINITE_FIELD_POW_CARD])
     `ring_homomorphism(f,k) (h:A->B)` THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `u:A`; `v:A`] TME_CURVE_MAP_EQ) THEN
    ASM_REWRITE_TAC[]]);;

let TME_CARD_FROB_POINTS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> CARD {p | ec_curve(k,h a1,h a2,h a3,h a4,h a6) p /\
                      ec_qfrob k (CARD(ring_carrier f)) p = p} =
            CARD(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TME_FROB_POINTS) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
                option_INJ; PAIR_EQ; ec_curve] THEN
    MESON_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CARD_FIBRES) THEN
    ASM_SIMP_TAC[]]);;

(* Isogenous curves over a finite field f have the same number of points.    *)

let EC_ISOGENY_COUNT_FINITE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 g.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(k,h a1,h a2,h a3,h a4,h a6) /\ FINITE g /\
        (!p. p IN g ==> ec_qfrob k (CARD(ring_carrier f)) p IN g)
        ==> ?b4 b6. b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
                    h b4 = ec_velu_a4(k,h a1,h a2,h a3,h a4,h a6) g /\
                    h b6 = ec_velu_a6(k,h a1,h a2,h a3,h a4,h a6) g /\
                    ~(ec_disc(f,a1,a2,a3,b4,b6) = ring_0 f) /\
                    CARD(ec_curve(f,a1,a2,a3,b4,b6)) =
                    CARD(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `prime(ring_char(k:B ring)) /\
    ?r. 1 <= r /\ CARD(ring_carrier(f:A ring)) = ring_char k EXP r`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN
    UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\
    h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k ((h:A->B) a1) (CARD(ring_carrier(f:A ring))) = h a1 /\
    ring_pow k (h a2) (CARD(ring_carrier f)) = h a2 /\
    ring_pow k (h a3) (CARD(ring_carrier f)) = h a3 /\
    ring_pow k (h a4) (CARD(ring_carrier f)) = h a4 /\
    ring_pow k (h a6) (CARD(ring_carrier f)) = h a6`
  STRIP_ASSUME_TAC THENL
   [FIND_ASSUM (fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                                      FINITE_FIELD_POW_CARD])
     `ring_homomorphism(f,k) (h:A->B)`;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `CARD(ring_carrier(f:A ring))`;
                 `g:(B#B)option->bool`] VELU_QFROB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `g:(B#B)option->bool`]
    VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`;
                 `ec_velu_a6(k,(h:A->B) a1,h a2,h a3,h a4,h a6) g`]
    TME_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`;
                 `ec_velu_a4(k,(h:A->B) a1,h a2,h a3,h a4,h a6) g`]
    TME_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`b4:A`; `b6:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `b4:A`; `b6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `g:(B#B)option->bool`]
      VELU_NONSINGULAR) THEN
    ASM_REWRITE_TAC[ec_velu];
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `b4:A`; `b6:A`] TME_CARD_FROB_POINTS) THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] TME_CARD_FROB_POINTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`;
                   `CARD(ring_carrier(f:A ring))`; `g:(B#B)option->bool`]
      EC_ISOGENY_COUNT) THEN
    ASM_REWRITE_TAC[ec_velu] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o GSYM o CONJUNCT2 o CONJUNCT2)]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tatemod_iface;;
type_invention_error := ellport_tatemod_tie;;
