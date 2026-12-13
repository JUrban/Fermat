(* ========================================================================= *)
(* Divisors of a function field, their degree, principal divisors, Pic and   *)
(* Pic0 with its torsion, and the evaluation of a function on a divisor.     *)
(*                                                                           *)
(* Divisors are free_abelian_group {w | curve_place (k,l) h w}, frags of     *)
(* places. The degree is a homomorphism to the integers                      *)
(* (CURVE_DIVISOR_DEGREE_HOMOMORPHISM). The principal divisors form a        *)
(* subgroup (CURVE_PRINCIPAL_DIVISORS_SUBGROUP), of degree 0 when every      *)
(* nonzero function has a divisor of degree 0                                *)
(* (CURVE_PRINCIPAL_DIVISOR_DEGREE). curve_pic and curve_pic0 are quotient   *)
(* groups; the class of D is the right coset of D (CURVE_PIC0, _ID, _MUL,    *)
(* and CURVE_PIC0_EQ_ID: the coset is the identity iff D is principal), and  *)
(* the n-torsion is the set of x with group_pow x n the identity             *)
(* (CURVE_PIC0_TORSION_SUBGROUP). curve_divisor_eval (k,l) h x d is the      *)
(* product of the values of x at the places to the multiplicities, integer   *)
(* powers as group_zpow in the unit group of k (0 ^ n at a value 0):         *)
(* CURVE_DIVISOR_EVAL_ADD, _MUL, _CMUL, _ZPOW, _SUB_OF, _NONZERO, and _ZERO  *)
(* (zero iff some value on the support is 0).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 51 theorems of this file are kept.  *)

needs "FLT/curveresidue.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* The sum over the support of the multiplicities times the degrees of the   *)
(* places. Divisors are free_abelian_group {w | curve_place (k,l) h w}, with *)
(* no constant.                                                              *)
let curve_divisor_degree = new_definition
 `curve_divisor_degree (k:A ring,l:B ring) (h:A->B) (d:(B->bool)frag) =
        isum (frag_support d)
             (\w. dest_frag d w * &(curve_place_degree (k,l) h w))`;;

(* The subgroup of the divisors D that are the divisor of some nonzero x.    *)
let curve_principal_divisors = new_definition
 `curve_principal_divisors (k:A ring,l:B ring) (h:A->B) =
        {d:(B->bool)frag |
           d IN group_carrier
                 (free_abelian_group {w | curve_place (k,l) h w}) /\
           ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               !w. curve_place (k,l) h w
                   ==> dest_frag d w = curve_ord l w x}`;;

(* Every nonzero x has a divisor, and it has degree 0.                       *)
let curve_has_principal_divisors = new_definition
 `curve_has_principal_divisors (k:A ring,l:B ring) (h:A->B) <=>
        !x. x IN ring_carrier l /\ ~(x = ring_0 l)
            ==> ?d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                    (!w. curve_place (k,l) h w
                         ==> dest_frag d w = curve_ord l w x) /\
                    curve_divisor_degree (k,l) h d = &0`;;

(* The divisors of degree 0 modulo the principal divisors of degree 0; the   *)
(* class of D is the right coset of D (CURVE_PIC0).                          *)
let curve_pic0 = new_definition
 `curve_pic0 (k:A ring,l:B ring) (h:A->B) =
        quotient_group
         (subgroup_generated
           (free_abelian_group {w | curve_place (k,l) h w})
           {d | curve_divisor_degree (k,l) h d = &0})
         (curve_principal_divisors (k,l) h INTER
          {d | curve_divisor_degree (k,l) h d = &0})`;;

(* The product over the support of the values at the places to the           *)
(* multiplicities, integer powers as group_zpow in the unit group of k (at a *)
(* value 0 this is 0 ^ n).                                                   *)
let curve_divisor_eval = new_definition
 `curve_divisor_eval (k:A ring,l:B ring) (h:A->B) (x:B) (d:(B->bool)frag) =
        ring_product k (frag_support d)
          (\w. group_zpow (unit_group k) (curve_eval (k,l) h w x)
                          (dest_frag d w))`;;

(* ------------------------------------------------------------------------- *)
(* Divisors, degree, principal divisors, Pic and Pic0                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The degree of a divisor                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_DEGREE_SUBSET = prove
 (`!k l (h:A->B) d s.
        FINITE s /\ frag_support d SUBSET s
        ==> curve_divisor_degree (k,l) h d =
            isum s (\w. dest_frag d w * &(curve_place_degree (k,l) h w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_degree] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN SIMP_TAC[INT_MUL_LZERO]);;

let CURVE_DIVISOR_DEGREE_UNION = prove
 (`!k l (h:A->B) d e c.
        frag_support c SUBSET frag_support d UNION frag_support e
        ==> curve_divisor_degree (k,l) h c =
            isum (frag_support d UNION frag_support e)
             (\w. dest_frag c w * &(curve_place_degree (k,l) h w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_DEGREE_SUBSET THEN
  ASM_REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT]);;

let CURVE_DIVISOR_DEGREE_0 = prove
 (`!k l (h:A->B). curve_divisor_degree (k,l) h frag_0 = &0`,
  REWRITE_TAC[curve_divisor_degree; FRAG_SUPPORT_0; ISUM_CLAUSES]);;

let CURVE_DIVISOR_DEGREE_OF = prove
 (`!k l (h:A->B) w.
        curve_divisor_degree (k,l) h (frag_of w) =
        &(curve_place_degree (k,l) h w)`,
  REWRITE_TAC[curve_divisor_degree; FRAG_SUPPORT_OF; ISUM_SING;
              DEST_FRAG_OF; INT_MUL_LID]);;

let CURVE_DIVISOR_DEGREE_ADD = prove
 (`!k l (h:A->B) d e.
        curve_divisor_degree (k,l) h (frag_add d e) =
        curve_divisor_degree (k,l) h d + curve_divisor_degree (k,l) h e`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
    [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
     `e:(B->bool)frag`; t] CURVE_DIVISOR_DEGREE_UNION))
   [`frag_add (d:(B->bool)frag) e`; `d:(B->bool)frag`; `e:(B->bool)frag`] THEN
  REWRITE_TAC[FRAG_SUPPORT_ADD; SUBSET_UNION] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[DEST_FRAG_ADD; INT_ADD_RDISTRIB] THEN
  SIMP_TAC[ISUM_ADD; FINITE_UNION; FINITE_FRAG_SUPPORT]);;

let CURVE_DIVISOR_DEGREE_NEG = prove
 (`!k l (h:A->B) d.
        curve_divisor_degree (k,l) h (frag_neg d) =
        --(curve_divisor_degree (k,l) h d)`,
  REWRITE_TAC[curve_divisor_degree; FRAG_SUPPORT_NEG; DEST_FRAG_NEG;
              INT_MUL_LNEG; ISUM_NEG]);;

let CURVE_DIVISOR_DEGREE_SUB = prove
 (`!k l (h:A->B) d e.
        curve_divisor_degree (k,l) h (frag_sub d e) =
        curve_divisor_degree (k,l) h d - curve_divisor_degree (k,l) h e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub (d:(B->bool)frag) e = frag_add d (frag_neg e)`] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_NEG] THEN
  INT_ARITH_TAC);;

let CURVE_DIVISOR_DEGREE_CMUL = prove
 (`!k l (h:A->B) n d.
        curve_divisor_degree (k,l) h (frag_cmul n d) =
        n * curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_cmul n (d:(B->bool)frag)`; `frag_support (d:(B->bool)frag)`]
    CURVE_DIVISOR_DEGREE_SUBSET) THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; FRAG_SUPPORT_CMUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_divisor_degree; DEST_FRAG_CMUL; GSYM INT_MUL_ASSOC;
              ISUM_LMUL]);;

let CURVE_DIVISOR_DEGREE_SINGLE = prove
 (`!k l (h:A->B) w n.
        curve_divisor_degree (k,l) h (frag_cmul n (frag_of w)) =
        n * &(curve_place_degree (k,l) h w)`,
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF]);;

let CURVE_DIVISOR_DEGREE_NONNEG = prove
 (`!k l (h:A->B) d.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> &0 <= dest_frag d w)
        ==> &0 <= curve_divisor_degree (k,l) h d`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_degree] THEN
  MATCH_MP_TAC ISUM_POS_LE THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
  ASM_MESON_TAC[]);;

let CURVE_DIVISOR_EQ = prove
 (`!k l (h:A->B) d e.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = dest_frag e w)
        ==> d = e`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
  X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Divisors of degree 0                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_DEGREE_ZERO_SUBGROUP = prove
 (`!k l (h:A->B).
        {d | d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0}
        subgroup_of free_abelian_group {w | curve_place (k,l) h w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; CURVE_DIVISOR_DEGREE_0;
              CURVE_DIVISOR_DEGREE_NEG; CURVE_DIVISOR_DEGREE_ADD] THEN
  SIMP_TAC[INT_NEG_0; INT_ADD_LID]);;

let CURVE_DIVISOR_DEGREE_ZERO = prove
 (`!k l (h:A->B).
        group_carrier
         (subgroup_generated
           (free_abelian_group {w | curve_place (k,l) h w})
           {d | curve_divisor_degree (k,l) h d = &0}) =
        {d | d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0}`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
  SUBGOAL_THEN
   `group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
    INTER {d | curve_divisor_degree (k,l) h d = &0} =
    {d | d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w})
         /\ curve_divisor_degree (k,l) h d = &0}`
  SUBST1_TAC THENL
   [SET_TAC[];
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ZERO_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors                                                        *)
(* ------------------------------------------------------------------------- *)

let IN_CURVE_PRINCIPAL_DIVISORS = prove
 (`!k l (h:A->B) d.
        d IN curve_principal_divisors (k,l) h <=>
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
            !w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w x`,
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM]);;

let CURVE_PRINCIPAL_DIVISORS_SUBGROUP = prove
 (`!k l (h:A->B).
        field l
        ==> curve_principal_divisors (k,l) h subgroup_of
            free_abelian_group {w | curve_place (k,l) h w}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_CURVE_PRINCIPAL_DIVISORS] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[CONJUNCT2 FREE_ABELIAN_GROUP; DEST_FRAG_0; DEST_FRAG_NEG;
              DEST_FRAG_ADD] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_1 l:B` THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_ORD_1 th]);
    X_GEN_TAC `d:(B->bool)frag` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_inv l x:B` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `e:(B->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `ring_mul l x y:B` THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `x:B`; `y:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[]]);;

(* Principal divisors have degree 0 *)
let CURVE_PRINCIPAL_DIVISOR_DEGREE = prove
 (`!k l (h:A->B) d.
        curve_has_principal_divisors (k,l) h /\
        d IN curve_principal_divisors (k,l) h
        ==> curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_has_principal_divisors; IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:(B->bool)frag = e` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `e:(B->bool)frag`] CURVE_DIVISOR_EQ) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pic and Pic0                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_SUBGROUP = prove
 (`!k l (h:A->B).
        field l
        ==> (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            subgroup_of free_abelian_group {w | curve_place (k,l) h w}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_principal_divisors (k,l) (h:A->B) INTER
    {d | curve_divisor_degree (k,l) h d = &0} =
    curve_principal_divisors (k,l) h INTER
    {d | d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w})
         /\ curve_divisor_degree (k,l) h d = &0}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                IN_CURVE_PRINCIPAL_DIVISORS] THEN
    SMT_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[CURVE_PRINCIPAL_DIVISORS_SUBGROUP;
                 CURVE_DIVISOR_DEGREE_ZERO_SUBGROUP]]);;

let CURVE_PIC0_SUBGROUP_GENERATED = prove
 (`!k l (h:A->B).
        field l
        ==> (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            subgroup_of
            subgroup_generated
             (free_abelian_group {w | curve_place (k,l) h w})
             {d | curve_divisor_degree (k,l) h d = &0}`,
  SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED; CURVE_PIC0_SUBGROUP;
           INTER_SUBSET]);;

let ABELIAN_CURVE_PIC0 = prove
 (`!k l (h:A->B). field l ==> abelian_group(curve_pic0 (k,l) h)`,
  SIMP_TAC[curve_pic0; ABELIAN_QUOTIENT_GROUP; ABELIAN_SUBGROUP_GENERATED;
           ABELIAN_FREE_ABELIAN_GROUP; CURVE_PIC0_SUBGROUP_GENERATED]);;

let CURVE_PIC0_NORMAL = prove
 (`!k l (h:A->B).
        field l
        ==> (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0})
            normal_subgroup_of
            subgroup_generated
             (free_abelian_group {w | curve_place (k,l) h w})
             {d | curve_divisor_degree (k,l) h d = &0}`,
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
           ABELIAN_FREE_ABELIAN_GROUP; CURVE_PIC0_SUBGROUP_GENERATED]);;

let CURVE_PIC0 = prove
 (`!k l (h:A->B).
        field l
        ==> group_carrier(curve_pic0 (k,l) h) =
            {right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d |d|
             d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CURVE_PIC0_NORMAL] THEN
  REWRITE_TAC[RIGHT_COSET_SUBGROUP_GENERATED; CURVE_DIVISOR_DEGREE_ZERO] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let CURVE_PIC0_ID = prove
 (`!k l (h:A->B).
        field l
        ==> group_id(curve_pic0 (k,l) h) =
            curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}`,
  SIMP_TAC[curve_pic0; QUOTIENT_GROUP; CURVE_PIC0_NORMAL]);;

let CURVE_PIC0_MUL = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0
        ==> group_mul (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) e) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_add d e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `e:(B->bool)frag`] QUOTIENT_GROUP_MUL) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               RIGHT_COSET_SUBGROUP_GENERATED;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED));
               CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))]);;

(* The coset of D is the identity iff D is principal *)
let CURVE_PIC0_EQ_ID = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d =
             group_id(curve_pic0 (k,l) h) <=>
             d IN curve_principal_divisors (k,l) h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0_ID] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CURVE_PIC0_SUBGROUP] THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM]);;

let CURVE_PIC0_TORSION_SUBGROUP = prove
 (`!k l (h:A->B) n.
        field l
        ==> {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}
            subgroup_of curve_pic0 (k,l) h`,
  SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT; ABELIAN_CURVE_PIC0]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of a function on a divisor                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integer powers in the unit group of a ring                                *)
(* ------------------------------------------------------------------------- *)

let UNIT_GROUP_ZPOW_POW = prove
 (`!k (c:A) (m:num).
        group_zpow (unit_group k) c (&m) = ring_pow k c m /\
        group_zpow (unit_group k) c (-- &m) = ring_inv k (ring_pow k c m)`,
  REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP]);;

let UNIT_GROUP_ZPOW_IN_CARRIER = prove
 (`!k (c:A) n.
        c IN ring_carrier k
        ==> group_zpow (unit_group k) c n IN ring_carrier k`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  SIMP_TAC[UNIT_GROUP_ZPOW_POW; RING_POW; RING_INV]);;

let UNIT_GROUP_ZPOW_1 = prove
 (`!k n. group_zpow (unit_group k) (ring_1 k:A) n = ring_1 k`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  REWRITE_TAC[UNIT_GROUP_ZPOW_POW; RING_POW_ONE; RING_INV_1]);;

let UNIT_GROUP_ZPOW_0 = prove
 (`!k n. group_zpow (unit_group k) (ring_0 k:A) n =
         if n = &0 then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  REWRITE_TAC[UNIT_GROUP_ZPOW_POW; RING_POW_ZERO; INT_NEG_EQ_0;
              INT_OF_NUM_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_INV_0; RING_INV_1]);;

let UNIT_GROUP_ZPOW_MUL = prove
 (`!k (a:A) b n.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> group_zpow (unit_group k) (ring_mul k a b) n =
            ring_mul k (group_zpow (unit_group k) a n)
                       (group_zpow (unit_group k) b n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[UNIT_GROUP_ZPOW_POW; RING_MUL_POW; RING_INV_MUL; RING_POW]);;

let FIELD_IN_UNIT_GROUP = prove
 (`!k (c:A).
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> c IN group_carrier(unit_group k)`,
  SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING]);;

let UNIT_GROUP_ZPOW_NONZERO = prove
 (`!k (c:A) n.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> ~(group_zpow (unit_group k) c n = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group k:A group`; `c:A`; `n:int`] GROUP_ZPOW) THEN
  ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING]);;

let UNIT_GROUP_ZPOW_ADD = prove
 (`!k (c:A) m n.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> group_zpow (unit_group k) c (m + n) =
            ring_mul k (group_zpow (unit_group k) c m)
                       (group_zpow (unit_group k) c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group k:A group`; `c:A`; `m:int`; `n:int`]
    GROUP_ZPOW_ADD) THEN
  ASM_SIMP_TAC[FIELD_IN_UNIT_GROUP] THEN REWRITE_TAC[UNIT_GROUP]);;

let UNIT_GROUP_ZPOW_ZPOW = prove
 (`!k (c:A) m n.
        field k /\ c IN ring_carrier k
        ==> group_zpow (unit_group k) c (m * n) =
            group_zpow (unit_group k) (group_zpow (unit_group k) c m) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `c:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[UNIT_GROUP_ZPOW_0; INT_ENTIRE] THEN
    ASM_CASES_TAC `m:int = &0` THEN
    ASM_REWRITE_TAC[UNIT_GROUP_ZPOW_1; UNIT_GROUP_ZPOW_0];
    MATCH_MP_TAC GROUP_ZPOW_MUL THEN MATCH_MP_TAC FIELD_IN_UNIT_GROUP THEN
    ASM_REWRITE_TAC[]]);;

let RING_PRODUCT_ZPOW = prove
 (`!k (f:K->A) s n.
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier k)
        ==> ring_product k s (\i. group_zpow (unit_group k) (f i) n) =
            group_zpow (unit_group k) (ring_product k s f) n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; UNIT_GROUP_ZPOW_1; FORALL_IN_INSERT] THEN
  ASM_SIMP_TAC[UNIT_GROUP_ZPOW_MUL; RING_PRODUCT;
               UNIT_GROUP_ZPOW_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Working forms of the definition                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_EVAL_SUPERSET = prove
 (`!k l (h:A->B) x d s.
        frag_support d SUBSET s
        ==> curve_divisor_eval (k,l) h x d =
            ring_product k s
              (\w. group_zpow (unit_group k) (curve_eval (k,l) h w x)
                              (dest_frag d w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_eval] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ZPOW_0; UNIT_GROUP]);;

let CURVE_DIVISOR_SUPPORT_PLACE = prove
 (`!k l (h:A->B) d v.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        v IN frag_support d
        ==> curve_place (k,l) h v`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[]);;

let FRAG_SUPPORT_CMUL_OF_SING = prove
 (`!n (w:B->bool) v. v IN frag_support (frag_cmul n (frag_of w)) ==> v = w`,
  REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The targets                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_EVAL_IN_CARRIER = prove
 (`!k l (h:A->B) x d. curve_divisor_eval (k,l) h x d IN ring_carrier k`,
  REWRITE_TAC[curve_divisor_eval; RING_PRODUCT]);;

let CURVE_DIVISOR_EVAL_0 = prove
 (`!k l (h:A->B) x. curve_divisor_eval (k,l) h x frag_0 = ring_1 k`,
  REWRITE_TAC[curve_divisor_eval; FRAG_SUPPORT_0; RING_PRODUCT_CLAUSES]);;

let CURVE_DIVISOR_EVAL_SINGLE = prove
 (`!k l (h:A->B) x w n.
        curve_divisor_eval (k,l) h x (frag_cmul n (frag_of w)) =
        group_zpow (unit_group k) (curve_eval (k,l) h w x) n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `frag_cmul n (frag_of (w:B->bool))`; `{w:B->bool}`]
    CURVE_DIVISOR_EVAL_SUPERSET) THEN
  ANTS_TAC THENL
   [MESON_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_PRODUCT_SING; DEST_FRAG_CMUL; DEST_FRAG_OF;
              INT_MUL_RID] THEN
  SIMP_TAC[UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_ADD = prove
 (`!k l (h:A->B) x d e.
        field k /\
        (!w. w IN frag_support d ==> ~(curve_eval (k,l) h w x = ring_0 k)) /\
        (!w. w IN frag_support e ==> ~(curve_eval (k,l) h w x = ring_0 k))
        ==> curve_divisor_eval (k,l) h x (frag_add d e) =
            ring_mul k (curve_divisor_eval (k,l) h x d)
                       (curve_divisor_eval (k,l) h x e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; t;
                   `frag_support d UNION frag_support (e:(B->bool)frag)`]
      CURVE_DIVISOR_EVAL_SUPERSET) THEN
    REWRITE_TAC[FRAG_SUPPORT_ADD; SUBSET_UNION] THEN DISCH_THEN SUBST1_TAC)
   [`frag_add d (e:(B->bool)frag)`; `d:(B->bool)frag`; `e:(B->bool)frag`] THEN
  SIMP_TAC[GSYM RING_PRODUCT_MUL; FINITE_UNION; FINITE_FRAG_SUPPORT;
           UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_UNION; DEST_FRAG_ADD] THEN
  DISCH_TAC THEN MATCH_MP_TAC UNIT_GROUP_ZPOW_ADD THEN
  ASM_MESON_TAC[CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_NONZERO = prove
 (`!k l (h:A->B) x d.
        field k /\
        (!w. w IN frag_support d ==> ~(curve_eval (k,l) h w x = ring_0 k))
        ==> ~(curve_divisor_eval (k,l) h x d = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[curve_divisor_eval] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\y:A. ~(y = ring_0 k)`]
    RING_PRODUCT_CLOSED)) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC UNIT_GROUP_ZPOW_NONZERO THEN
  ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_CMUL = prove
 (`!k l (h:A->B) x d n.
        field k
        ==> curve_divisor_eval (k,l) h x (frag_cmul n d) =
            group_zpow (unit_group k) (curve_divisor_eval (k,l) h x d) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `frag_cmul n (d:(B->bool)frag)`;
                 `frag_support(d:(B->bool)frag)`]
    CURVE_DIVISOR_EVAL_SUPERSET) THEN
  REWRITE_TAC[FRAG_SUPPORT_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_divisor_eval] THEN
  SIMP_TAC[GSYM RING_PRODUCT_ZPOW; FINITE_FRAG_SUPPORT;
           UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[DEST_FRAG_CMUL] THEN
  ONCE_REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC UNIT_GROUP_ZPOW_ZPOW THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_MUL = prove
 (`!k l (h:A->B) x y d.
        field_extension (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. w IN frag_support d ==> curve_place_degree (k,l) h w = 1) /\
        (!w. w IN frag_support d ==> x IN w) /\
        (!w. w IN frag_support d ==> y IN w)
        ==> curve_divisor_eval (k,l) h (ring_mul l x y) d =
            ring_mul k (curve_divisor_eval (k,l) h x d)
                       (curve_divisor_eval (k,l) h y d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[curve_divisor_eval] THEN
  SIMP_TAC[GSYM RING_PRODUCT_MUL; FINITE_FRAG_SUPPORT;
           UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `x:B`; `y:B`] CURVE_EVAL_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CURVE_DIVISOR_SUPPORT_PLACE]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC UNIT_GROUP_ZPOW_MUL THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_SUB_OF = prove
 (`!k l (h:A->B) x w w'.
        field k /\
        ~(curve_eval (k,l) h w x = ring_0 k) /\
        ~(curve_eval (k,l) h w' x = ring_0 k)
        ==> curve_divisor_eval (k,l) h x (frag_sub (frag_of w) (frag_of w')) =
            ring_div k (curve_eval (k,l) h w x) (curve_eval (k,l) h w' x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub (frag_of (w:B->bool)) (frag_of w') =
    frag_add (frag_cmul (&1) (frag_of w))
             (frag_cmul (-- &1) (frag_of w'))`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CURVE_DIVISOR_EVAL_ADD o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `v:B->bool` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP FRAG_SUPPORT_CMUL_OF_SING) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_EVAL_SINGLE; UNIT_GROUP_ZPOW_POW] THEN
  SIMP_TAC[RING_POW_1; CURVE_EVAL_IN_CARRIER; ring_div]);;

let CURVE_DIVISOR_EVAL_ZPOW = prove
 (`!k l (h:A->B) x d (n:int).
        field_extension (k,l) h /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. w IN frag_support d ==> curve_place_degree (k,l) h w = 1) /\
        (!w. w IN frag_support d ==> curve_ord l w x = &0)
        ==> curve_divisor_eval (k,l) h (group_zpow (unit_group l) x n) d =
            group_zpow (unit_group k) (curve_divisor_eval (k,l) h x d) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[curve_divisor_eval] THEN
  SIMP_TAC[GSYM RING_PRODUCT_ZPOW; FINITE_FRAG_SUPPORT;
           UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`;
                 `n:int`] CURVE_EVAL_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CURVE_DIVISOR_SUPPORT_PLACE]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[field_extension]) THEN
  ASM_SIMP_TAC[GSYM UNIT_GROUP_ZPOW_ZPOW; CURVE_EVAL_IN_CARRIER] THEN
  REWRITE_TAC[INT_MUL_SYM]);;
