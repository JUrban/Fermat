(* ========================================================================= *)
(* THE CLASSES OF J_0(p) THAT ARE DIVISIBLE BY EVERY POWER OF q AMONG THE    *)
(* CLASSES FIXED BY AN INERTIA GROUP: A SUBGROUP, MAPPED TO ITSELF BY THE    *)
(* DECOMPOSITION GROUP, IN WHICH EVERY CLASS HAS A q-TH ROOT.                *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p with the  *)
(* action mg_jzero_act k of the automorphisms of k, (v,m) a valuation ring   *)
(* of k with its maximal ideal, and                                          *)
(* jzero_inertia_divisible k h p (v,m) q (FLT/mg_eisenstein_part.ml)         *)
(* the classes that for every j are a q^j-th power of a class fixed by the   *)
(* inertia group of (v,m). The file proves, without any hypothesis on the    *)
(* reduction of the curve:                                                   *)
(*  - X0GOOD_GROUP: these classes form a subgroup of J that the              *)
(*    decomposition group of m maps to itself (the inertia group is normal   *)
(*    in the decomposition group);                                           *)
(*  - X0GOOD_ROOTS: each of them has a q-th root among them (the q-th roots  *)
(*    of a class are finitely many, so one of them is a q^j-th power of a    *)
(*    fixed class for infinitely many j, hence for all j).                   *)
(* Both come from three general lemmas on an abelian group with a set of     *)
(* endomorphisms (section 1): GROUP_FIXED_DIVISIBLE_                         *)
(* SUBGROUP, GROUP_FIXED_DIVISIBLE_STABLE, GROUP_FIXED_DIVISIBLE_ROOT.       *)
(* Numeral priority: num, pinned after the needs line; the interface is      *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_x0good_group_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;

let mg_x0good_group_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. An abelian group G, a family f of endomorphisms indexed by a set s, a  *)
(* number q: the elements that for every j are a q^j-th power of an element  *)
(* fixed by the family.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* They form a subgroup.                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_FIXED_DIVISIBLE_SUBGROUP = prove
 (`!(G:A group) (f:K->A->A) s q.
     abelian_group G /\
     (!a. a IN s ==> group_homomorphism (G,G) (f a))
     ==> {x | x IN group_carrier G /\
              !j. ?y. y IN group_carrier G /\
                      (!a. a IN s ==> f a y = y) /\
                      group_pow G y (q EXP j) = x} subgroup_of G`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom" THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; GROUP_ID] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `group_id G:A` THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN
    ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN INTRO_TAC "xc dv" THEN
    ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `j:num` THEN
    REMOVE_THEN "dv" (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    EXISTS_TAC `group_inv G y:A` THEN
    ASM_SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW] THEN
    ASM_SMT_TAC[group_homomorphism];
    MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dx"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dz"))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `j:num` THEN
    REMOVE_THEN "dx" (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "dz" (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    EXISTS_TAC `group_mul G y w:A` THEN
    ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW] THEN
    ASM_SMT_TAC[group_homomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism g that normalizes the family (every f a o g is g o f b    *)
(* for some b of the family) maps them to themselves.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_FIXED_DIVISIBLE_STABLE = prove
 (`!(G:A group) (f:K->A->A) s q g.
     group_homomorphism (G,G) g /\
     (!a y. a IN s /\ y IN group_carrier G
            ==> ?b. b IN s /\ f a (g y) = g (f b y))
     ==> !x. x IN {x | x IN group_carrier G /\
                       !j. ?y. y IN group_carrier G /\
                               (!a. a IN s ==> f a y = y) /\
                               group_pow G y (q EXP j) = x}
             ==> g x IN {x | x IN group_carrier G /\
                             !j. ?y. y IN group_carrier G /\
                                     (!a. a IN s ==> f a y = y) /\
                                     group_pow G y (q EXP j) = x}`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom norm" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  INTRO_TAC "xc dv" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `j:num` THEN
  REMOVE_THEN "dv" (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o SPEC `j:num`) THEN
  EXISTS_TAC `(g:A->A) y` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "norm" (MP_TAC o SPECL [`a:K`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)])]);;

(* ------------------------------------------------------------------------- *)
(* If the elements killed by q are finitely many, each of them has a q-th    *)
(* root among them: for every j the element x = y^(q^(j+1)), y fixed, has    *)
(* the q-th root y^(q^j); the q-th roots of x are finitely many, so one of   *)
(* them occurs for infinitely many j, and a q^n-th power of a fixed element  *)
(* is a q^i-th power of a fixed element for every i <= n.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_FIXED_DIVISIBLE_ROOT = prove
 (`!(G:A group) (f:K->A->A) s q x.
     abelian_group G /\
     (!a. a IN s ==> group_homomorphism (G,G) (f a)) /\
     FINITE {y | y IN group_carrier G /\ group_pow G y q = group_id G} /\
     x IN {x | x IN group_carrier G /\
               !j. ?y. y IN group_carrier G /\
                       (!a. a IN s ==> f a y = y) /\
                       group_pow G y (q EXP j) = x}
     ==> ?z. z IN {x | x IN group_carrier G /\
                       !j. ?y. y IN group_carrier G /\
                               (!a. a IN s ==> f a y = y) /\
                               group_pow G y (q EXP j) = x} /\
             group_pow G z q = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  INTRO_TAC "ab hom fin xc dv" THEN
  SUBGOAL_THEN
   `!j. ?r:A. r IN group_carrier G /\ group_pow G r q = x /\
              ?y. y IN group_carrier G /\
                  (!a:K. a IN s ==> f a y = y) /\
                  group_pow G y (q EXP j) = r`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN
    USE_THEN "dv" (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o SPEC `SUC j`) THEN
    EXISTS_TAC `group_pow G (y:A) (q EXP j)` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW];
      UNDISCH_THEN `group_pow G (y:A) (q EXP SUC j) = x`
       (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXP] THEN MATCH_ACCEPT_TAC MULT_SYM;
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->A` (LABEL_TAC "rr")) THEN
  SUBGOAL_THEN `FINITE(IMAGE (r:num->A) (:num))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\z:A. group_mul G z (r 0))
            {y | y IN group_carrier G /\ group_pow G y q = group_id G}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN
    EXISTS_TAC `group_div G ((r:num->A) j) (r 0)` THEN
    USE_THEN "rr" (fun th ->
      STRIP_ASSUME_TAC(SPEC `j:num` th) THEN
      STRIP_ASSUME_TAC(SPEC `0` th)) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN REWRITE_TAC[group_div] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                   GROUP_MUL_RINV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:num->A`; `(:num)`] FINITE_IMAGE_INFINITE) THEN
  ASM_REWRITE_TAC[num_INFINITE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` MP_TAC) THEN
  REWRITE_TAC[num_INFINITE_EQ; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "inf") THEN
  EXISTS_TAC `(r:num->A) c` THEN
  USE_THEN "rr" (STRIP_ASSUME_TAC o SPEC `c:num`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
  USE_THEN "inf" (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o SPEC `i:num`) THEN
  USE_THEN "rr" (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2 o SPEC `n:num`) THEN
  EXISTS_TAC `group_pow G (w:A) (q EXP (n - i))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW];
    X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP (ASSUME `(b:K) IN s`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    ASM_SIMP_TAC[GROUP_POW_POW; GSYM EXP_ADD; SUB_ADD]]);;

(* ========================================================================= *)
(* 2. THE AUTOMORPHISMS OF k ON J_0(p) AND THE GROUPS AT A PLACE.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of the decomposition group of m conjugates the inertia         *)
(* group of (v,m) into itself (MG_FROBENIUS_NORMALIZES_INERTIA of            *)
(* FLT/mg_ribet_lib.ml is the case of a Frobenius element; the same          *)
(* proof, from MG_INERTIA_NORMAL_IN_DECOMPOSITION).                          *)
(* ------------------------------------------------------------------------- *)

let MG_DECOMPOSITION_NORMALIZES_INERTIA = prove
 (`!(k:A ring) v m f t.
      ring_char k = 0 /\
      algebraic_extension (subfield_generated k {},k) I /\
      valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
      f IN group_carrier
            (decomposition_group (subfield_generated k {},k) I m) /\
      t IN group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)
      ==> group_mul (galois_group (subfield_generated k {},k) I)
            (group_inv (galois_group (subfield_generated k {},k) I) f)
            (group_mul (galois_group (subfield_generated k {},k) I) t f) IN
          group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    MG_INERTIA_NORMAL_IN_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_inv (decomposition_group (subfield_generated (k:A ring) {},k) I m)
              (f:A->A)` o CONJUNCT2) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; GALOIS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* J_0(p) is an abelian group on which the automorphisms of k act by group   *)
(* homomorphisms (MODULE_HECKE_MODULE_BAR of FLT/jzerohecke.ml,              *)
(* JZERO_GALOIS_ACTION of FLT/jzeromtorsionlevel.ml and                      *)
(* GALOIS_GROUP_JZERO_HOMOMORPHISM of FLT/eisquotient.ml, for the            *)
(* Galois group of k over its prime field: GALOIS_GROUP_RATIONAL).           *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_JZERO_FACTS = prove
 (`!(k:A ring) (h:real->A) p.
      algebraically_closed_field k /\
      ring_homomorphism (rational_field,k) h
      ==> abelian_group (jzero k h p) /\
          group_action (galois_group (subfield_generated k {},k) I)
            (group_carrier (jzero k h p)) (mg_jzero_act k) /\
          (!a. a IN group_carrier
                      (galois_group (subfield_generated k {},k) I)
               ==> group_homomorphism (jzero k h p,jzero k h p)
                     (mg_jzero_act k a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] JZERO_GALOIS_ACTION) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; mg_jzero_act];
    REPEAT STRIP_TAC THEN REWRITE_TAC[mg_jzero_act] THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN
    ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL]]);;

(* ========================================================================= *)
(* 3. THE TWO STATEMENTS ON jzero_inertia_divisible.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The subgroup, mapped to itself by the decomposition group: for a in the   *)
(* decomposition group, b in the inertia group and a class y the class       *)
(* b (a y) is a (b' y) with b' = a^-1 b a in the inertia group.              *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_GROUP = prove
 (`!(k:A ring) (h:real->A) p q vp mp.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p
    ==> jzero_inertia_divisible k h p (vp,mp) q subgroup_of jzero k h p /\
        !a x. a IN group_carrier
                    (decomposition_group (subfield_generated k {},k) I mp) /\
              x IN jzero_inertia_divisible k h p (vp,mp) q
              ==> mg_jzero_act k a x IN
                  jzero_inertia_divisible k h p (vp,mp) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] X0GOOD_JZERO_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2
   (LABEL_TAC "amul" o CONJUNCT2 o CONJUNCT2) (LABEL_TAC "ahom"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
        (subring_generated k vp) mp) SUBSET
    group_carrier (galois_group (subfield_generated k {},k) I) /\
    group_carrier
     (decomposition_group (subfield_generated (k:A ring) {},k) I mp) SUBSET
    group_carrier (galois_group (subfield_generated k {},k) I)`
  MP_TAC THENL
   [REWRITE_TAC[inertia_group; decomposition_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ig") (LABEL_TAC "dg"))] THEN
  REWRITE_TAC[jzero_inertia_divisible] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
      `group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
           (subring_generated k vp) mp)`; `q:num`]
     GROUP_FIXED_DIVISIBLE_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    CONJ_TAC THENL [USE_THEN "ab" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `b:A->A` THEN DISCH_TAC THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN USE_THEN "ig" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `(a:A->A) IN group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [USE_THEN "dg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
    `group_carrier
      (inertia_group (subfield_generated (k:A ring) {},k) I
         (subring_generated k vp) mp)`; `q:num`;
    `mg_jzero_act (k:A ring) a`]
   GROUP_FIXED_DIVISIBLE_STABLE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "ahom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A->A`; `y:mg_jzero_class`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(b:A->A) IN group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [USE_THEN "ig" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (galois_group (subfield_generated (k:A ring) {},k) I)
      (group_inv (galois_group (subfield_generated k {},k) I) a)
      (group_mul (galois_group (subfield_generated k {},k) I) b a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MG_DECOMPOSITION_NORMALIZES_INERTIA THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "amul" (fun th ->
    ASM_SIMP_TAC[GSYM th; GROUP_MUL; GROUP_INV]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The q-th roots: the classes of J_0(p) killed by q are finitely many       *)
(* (JZERO_TORSION_FINITE of FLT/mg_rb_jzero.ml).                             *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_ROOTS = prove
 (`!(k:A ring) (h:real->A) p q vp mp x.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p /\
    x IN jzero_inertia_divisible k h p (vp,mp) q
    ==> ?y. y IN jzero_inertia_divisible k h p (vp,mp) q /\
            group_pow (jzero k h p) y q = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero_inertia_divisible] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] X0GOOD_JZERO_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab")
   (LABEL_TAC "ahom" o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[qbar_setting]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
    `group_carrier
      (inertia_group (subfield_generated (k:A ring) {},k) I
         (subring_generated k vp) mp)`; `q:num`; `x:mg_jzero_class`]
   GROUP_FIXED_DIVISIBLE_ROOT) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ab" ACCEPT_TAC;
    X_GEN_TAC `b:A->A` THEN DISCH_TAC THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`b:A->A`,`b:A->A`) THEN
    REWRITE_TAC[GSYM SUBSET; inertia_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    FIRST_ASSUM ACCEPT_TAC]);;

the_interface := mg_x0good_group_saved_interface;;
type_invention_error := mg_x0good_group_saved_tie;;
