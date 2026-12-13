(* ========================================================================= *)
(* Groups with coordinates in a valued field: the levels of the points       *)
(* rational over a local layer, and the index of the p-th powers.            *)
(*                                                                           *)
(* The setting. k is an algebraic closure of Q with a valuation ring v over  *)
(* a prime p (maximal ideal mm, v the unit ball of an absolute value abv),   *)
(* z a primitive p-th root of 1 and lam = z - 1. H is a subgroup of an       *)
(* abelian group J with a coordinate map d : H -> mm^t, one to one and onto  *)
(* the t-tuples of mm, and rho x is the largest abv (d x j). The predicate   *)
(* kummer_coordinates asks: the group law is additive in the coordinates     *)
(* modulo products of radii; rho (x^p) = abv p * rho x for x <> 1 of radius  *)
(* below abv lam; an element <> 1 of H killed by p has radius abv lam; H has *)
(* exactly p^t elements killed by p; H is p-divisible; an element of radius  *)
(* below (abv lam)^p has exactly one p-th root of radius below abv lam. The  *)
(* kernel of the specialization of a covering with two components and a      *)
(* residue curve of genus 0 is such a group: FLT/mg_cover_kummer_k0.ml.      *)
(* The model is the group of 1-units of k, with t = 1 and d x = x - 1.       *)
(*                                                                           *)
(* The group G_f of the local layer f of FLT/mg_loc_defs.ml acts on H        *)
(* through act (kummer_layer_action): by homomorphisms, compatibly with the  *)
(* coordinates, d (act s x) j = s (d x j), and trivially on the elements     *)
(* killed by p. The points fixed by G_f (kummer_fixed) are the points with   *)
(* coordinates in the layer field F_f; their levels (kummer_level i) are the *)
(* points of radius at most (abv lam)^i, that is with coordinates in lam^i   *)
(* O_f. The results of this file:                                            *)
(*  - the radius of a quotient x / y is the largest abv (d x j - d y j)      *)
(*    (KUMMER_COORDINATES_METRIC), so the balls of H are subgroups and the   *)
(*    cosets of a level are the classes of coordinates modulo a power of     *)
(*    lam: the quotient of the level a by the level a + n has q^(n t)        *)
(*    elements, q = p^f (KUMMER_LEVEL_QUOTIENT_SIZE);                        *)
(*  - the p-th powers of the level 2 are the level p + 1 (KUMMER_LEVEL_POW); *)
(*  - the fixed points modulo their p-th powers have p^t q^((p-1) t)         *)
(*    elements (KUMMER_FIXED_INDEX, by ABELIAN_GROUP_POWERS_INDEX), and a    *)
(*    set of that size represents them (KUMMER_FIXED_REPRESENTATIVES).       *)
(*                                                                           *)
(* The one needs line is read as in a fresh load of that file. The text is   *)
(* read under pinned numeral priorities; the interface and the flag          *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 58 of the 59 theorems of this file are kept.  *)

let mg_cover_kummer_coords_saved_tie = !type_invention_error;;
(* The one needs line is read as in a fresh load of that file.               *)
type_invention_error := false;;
needs "FLT/mg_loc_units.ml";;
type_invention_error := true;;

let mg_cover_kummer_coords_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An absolute value whose unit ball is a subring is nonarchimedean; the     *)
(* order of two values by a quotient in the unit ball.                       *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_NONARCH = prove
 (`!(k:A ring) abv v.
        absolute_value k abv /\ v subring_of k /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1))
        ==> nonarchimedean_absolute_value k abv`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [CONJUNCT1(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED th)]) THEN
  X_GEN_TAC `n:int` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_int (k:A ring) n`) THEN
  REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `n:int`] RING_OF_INT) THEN
  ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING]);;

let ABSOLUTE_VALUE_UNIT_BALL_QUOTIENT = prove
 (`!(k:A ring) abv v c a.
        field k /\ absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        c IN ring_carrier k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> (abv c <= abv a <=> ring_div k c a IN v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (abv:A->real) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_div k c a:A`) THEN
  ASM_SIMP_TAC[RING_DIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A valuation ring that is the unit ball of an absolute value: its          *)
(* maximal ideal is the open unit ball and its units have absolute value     *)
(* 1.                                                                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_UNIT_BALL_FACTS = prove
 (`!(k:A ring) v mm abv.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) mm /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1))
        ==> nonarchimedean_absolute_value k abv /\
            (!a. a IN ring_carrier k ==> (a IN mm <=> abv a < &1)) /\
            (!u. ring_unit (subring_generated k v) u ==> abv u = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value (k:A ring) abv`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_UNIT_BALL_NONARCH THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{x:A | x IN ring_carrier k /\ abv x <= &1} = v`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ABBREV_TAC `mm' = {x:A | x IN ring_carrier k /\ abv x < &1}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm':A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (a IN mm <=> abv a < &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(a:A) IN v` THENL
     [SUBGOAL_THEN `(a:A) IN mm <=> a IN mm'` SUBST1_TAC THENL
       [MATCH_MP_TAC(MESON[]
         `!u p q. (u <=> ~p) /\ (u <=> ~q) ==> (p <=> q)`) THEN
        EXISTS_TAC `ring_unit (subring_generated k v) (a:A)` THEN
        CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "mm'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p <=> q)`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        UNDISCH_TAC `~((a:A) IN v)` THEN ASM_SIMP_TAC[] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:A) IN v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A) IN mm)` MP_TAC THENL
   [UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
    MATCH_MP_TAC EQ_IMP THEN
    FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC(SPEC `u:A` th) THEN
      FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  UNDISCH_TAC `(u:A) IN v` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The absolute values of lam = z - 1 and of p, for z a primitive p-th       *)
(* root of 1 in an algebraic closure of Q whose valuation ring over p is     *)
(* the unit ball of abv.                                                     *)
(* ------------------------------------------------------------------------- *)

let QBAR_PRIME_LAMBDA_ABSOLUTE_VALUE = prove
 (`!(k:A ring) v mm abv p z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        z IN ring_carrier k /\ ring_order k z = p
        ==> &0 < abv(ring_sub k z (ring_1 k)) /\
            abv(ring_sub k z (ring_1 k)) < &1 /\
            abv(ring_sub k z (ring_1 k)) pow (p - 1) =
            abv(ring_of_num k p) /\
            &0 < abv(ring_of_num k p) /\ abv(ring_of_num k p) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`]
    VALUATION_SUBRING_UNIT_BALL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `lam:A = ring_sub k z (ring_1 k)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN `(lam:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (abv:A->real) u = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) lam /\ abv lam < &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(lam:A) IN mm` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) lam pow (p - 1) = abv(ring_of_num k p)`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `ring_mul (k:A ring) (ring_pow k lam (p - 1)) u = ring_of_num k p`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
                 REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_THEN
     `(abv:A->real) lam pow (p - 1) = abv(ring_of_num (k:A ring) p)`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_of_num (k:A ring) p IN mm` THEN
    ASM_SIMP_TAC[RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The setting: a subgroup H of an abelian group J with coordinates d in the *)
(* maximal ideal mm, their radius rho, and the laws of the multiplication by *)
(* p (lam = z - 1 is written out as ring_sub k z (ring_1 k)).                *)
(* ------------------------------------------------------------------------- *)

let kummer_coordinates = new_definition
 `kummer_coordinates (k:A ring,v:A->bool,mm:A->bool,abv:A->real)
        (p:num,z:A) (J:B group,H:B->bool)
        (t:num,d:B->num->A,rho:B->real) <=>
   qbar_setting k /\ prime p /\ ~(p = 2) /\
   valuation_lies_over k (v,mm) p /\
   absolute_value k abv /\
   (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
   z IN ring_carrier k /\ ring_order k z = p /\
   abelian_group J /\ H subgroup_of J /\
   (!x a. rho x <= a <=> &0 <= a /\ !j. j < t ==> abv(d x j) <= a) /\
   (!x a. rho x < a <=> &0 < a /\ !j. j < t ==> abv(d x j) < a) /\
   (!x j. x IN H /\ j < t ==> d x j IN mm) /\
   (!j. j < t ==> d (group_id J) j = ring_0 k) /\
   (!x y. x IN H /\ y IN H /\ (!j. j < t ==> d x j = d y j) ==> x = y) /\
   (!c. (!j. j < t ==> c j IN mm)
        ==> ?x. x IN H /\ !j. j < t ==> d x j = c j) /\
   (!x y j. x IN H /\ y IN H /\ j < t
            ==> abv(ring_sub k (d (group_mul J x y) j)
                               (ring_add k (d x j) (d y j))) <=
                rho x * rho y) /\
   (!x. x IN H /\ ~(x = group_id J) /\
        rho x < abv(ring_sub k z (ring_1 k))
        ==> rho(group_pow J x p) = abv(ring_of_num k p) * rho x) /\
   (!u. u IN H /\ group_pow J u p = group_id J /\ ~(u = group_id J)
        ==> rho u = abv(ring_sub k z (ring_1 k))) /\
   {u | u IN H /\ group_pow J u p = group_id J} HAS_SIZE (p EXP t) /\
   (!y. y IN H ==> ?w. w IN H /\ group_pow J w p = y) /\
   (!y. y IN H /\ rho y < abv(ring_sub k z (ring_1 k)) pow p
        ==> (?w. w IN H /\ group_pow J w p = y /\
                 rho w < abv(ring_sub k z (ring_1 k)) /\
                 rho w * abv(ring_of_num k p) = rho y) /\
            (!w w'. w IN H /\ group_pow J w p = y /\
                    rho w < abv(ring_sub k z (ring_1 k)) /\
                    w' IN H /\ group_pow J w' p = y /\
                    rho w' < abv(ring_sub k z (ring_1 k))
                    ==> w = w'))`;;

(* ------------------------------------------------------------------------- *)
(* The action of the group G_f of the local layer f on H: by homomorphisms,  *)
(* compatibly with the coordinates, trivially on the elements killed by p.   *)
(* The points fixed by G_f and their levels.                                 *)
(* ------------------------------------------------------------------------- *)

let kummer_layer_action = new_definition
 `kummer_layer_action (k:A ring,mm:A->bool) (p:num,f:num)
        (J:B group,H:B->bool) (t:num,d:B->num->A) (act:(A->A)->B->B) <=>
   1 <= f /\
   (!s x. s IN group_carrier(local_layer_group k mm p f) /\ x IN H
          ==> act s x IN H /\ !j. j < t ==> d (act s x) j = s (d x j)) /\
   (!s x y. s IN group_carrier(local_layer_group k mm p f) /\
            x IN H /\ y IN H
            ==> act s (group_mul J x y) = group_mul J (act s x) (act s y)) /\
   (!s u. s IN group_carrier(local_layer_group k mm p f) /\
          u IN H /\ group_pow J u p = group_id J
          ==> act s u = u)`;;

let kummer_fixed = new_definition
 `kummer_fixed (k:A ring,mm:A->bool) (p:num,f:num)
        (H:B->bool,act:(A->A)->B->B) =
   {x | x IN H /\
        !s. s IN group_carrier(local_layer_group k mm p f)
            ==> act s x = x}`;;

let kummer_level = new_definition
 `kummer_level (k:A ring,mm:A->bool,abv:A->real) (p:num,z:A,f:num)
        (H:B->bool,rho:B->real,act:(A->A)->B->B) (i:num) =
   {x | x IN kummer_fixed (k,mm) (p,f) (H,act) /\
        rho x <= abv(ring_sub k z (ring_1 k)) pow i}`;;

(* ------------------------------------------------------------------------- *)
(* The clauses of the setting one by one (kummer_coordinates_clause i, i =   *)
(* 0 .. 21, in the order of the definition), and the facts on the base that  *)
(* follow from them.                                                         *)
(* ------------------------------------------------------------------------- *)

let kummer_coordinates_clause =
  let th = UNDISCH(fst(EQ_IMP_RULE(SPEC_ALL kummer_coordinates))) in
  let cjs = CONJUNCTS th in
  fun i -> GEN_ALL(DISCH_ALL(el i cjs));;

let KUMMER_COORDINATES_UNIT_BALL = kummer_coordinates_clause 5;;
let KUMMER_COORDINATES_RADIUS_LE = kummer_coordinates_clause 10;;
let KUMMER_COORDINATES_RADIUS_LT = kummer_coordinates_clause 11;;
let KUMMER_COORDINATES_IN_IDEAL = kummer_coordinates_clause 12;;
let KUMMER_COORDINATES_ID = kummer_coordinates_clause 13;;
let KUMMER_COORDINATES_INJECTIVE = kummer_coordinates_clause 14;;
let KUMMER_COORDINATES_SURJECTIVE = kummer_coordinates_clause 15;;
let KUMMER_COORDINATES_ADD = kummer_coordinates_clause 16;;
let KUMMER_COORDINATES_POW_SMALL = kummer_coordinates_clause 17;;
let KUMMER_COORDINATES_TORSION_RADIUS = kummer_coordinates_clause 18;;
let KUMMER_COORDINATES_TORSION_SIZE = kummer_coordinates_clause 19;;
let KUMMER_COORDINATES_DIVISIBLE = kummer_coordinates_clause 20;;
let KUMMER_COORDINATES_SMALL_ROOT = kummer_coordinates_clause 21;;

(* The first clauses of the setting as assumptions (the list of numbers).    *)

let KUMMER_CLAUSES_TAC l =
  MAP_EVERY (fun i ->
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP (kummer_coordinates_clause i))) l;;

(* Membership from an inclusion among the assumptions.                       *)

let KUMMER_SUBSET_TAC tm =
  UNDISCH_TAC tm THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* An instance of a labelled assumption, simplified by the other assumptions *)
(* (the assumption itself would rewrite its own instance to true).           *)

let KUMMER_INST_TAC lab tms =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN ASM_REWRITE_TAC[] THEN LABEL_TAC lab th);;

let KUMMER_COORDINATES_BASE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> qbar_setting k /\ prime p /\ ~(p = 2) /\
            valuation_lies_over k (v,mm) p /\
            z IN ring_carrier k /\ ring_order k z = p /\
            abelian_group J /\ H subgroup_of J /\
            H SUBSET group_carrier J /\
            field k /\ ~(ring_1 k = ring_0 k) /\
            absolute_value k abv /\
            nonarchimedean_absolute_value k abv /\
            valuation_subring k v /\
            maximal_ideal (subring_generated k v) mm /\
            v subring_of k /\ v SUBSET ring_carrier k /\ mm SUBSET v /\
            ring_sub k z (ring_1 k) IN ring_carrier k /\
            ring_sub k z (ring_1 k) IN v /\
            ring_sub k z (ring_1 k) IN mm /\
            ~(ring_sub k z (ring_1 k) = ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  KUMMER_CLAUSES_TAC [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`]
    VALUATION_SUBRING_UNIT_BALL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k):A IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(mm:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; FIELD_NONTRIVIAL; RING_SUB; RING_1]);;

let KUMMER_COORDINATES_LAMBDA = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> &0 < abv(ring_sub k z (ring_1 k)) /\
            abv(ring_sub k z (ring_1 k)) < &1 /\
            abv(ring_sub k z (ring_1 k)) pow (p - 1) =
            abv(ring_of_num k p) /\
            &0 < abv(ring_of_num k p) /\ abv(ring_of_num k p) < &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC QBAR_PRIME_LAMBDA_ABSOLUTE_VALUE THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `mm:A->bool`] THEN
  KUMMER_CLAUSES_TAC [0; 1; 3; 4; 5; 6; 7] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* abv c <= abv a exactly when c is a times an element of the unit ball.     *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_MULTIPLE = prove
 (`!(k:A ring) abv v c a.
        field k /\ absolute_value k abv /\ v SUBSET ring_carrier k /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        c IN ring_carrier k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> (abv c <= abv a <=> ?b. b IN v /\ c = ring_mul k a b)`,
  let lemma = prove
   (`!f c a:A. field f /\ c IN ring_carrier f /\ a IN ring_carrier f /\
               ~(a = ring_0 f)
               ==> c = ring_mul f a (ring_mul f c (ring_inv f a))`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_div k c a:A` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `v:A->bool`; `c:A`; `a:A`]
        ABSOLUTE_VALUE_UNIT_BALL_QUOTIENT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_div] THEN MATCH_MP_TAC lemma THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation ring and its maximal ideal by the absolute value; the       *)
(* coordinates and the radius of an element of H.                            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COORDINATES_VALUATION = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
            (!a. a IN ring_carrier k ==> (a IN mm <=> abv a < &1)) /\
            (!u. ring_unit (subring_generated k v) u ==> abv u = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_UNIT_BALL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`]
    VALUATION_SUBRING_UNIT_BALL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let KUMMER_COORDINATES_RADIUS_BOUNDS = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !x. x IN H
                ==> &0 <= rho x /\ rho x < &1 /\
                    (!j. j < t
                         ==> d x j IN ring_carrier k /\ d x j IN v /\
                             d x j IN mm /\ abv(d x j) <= rho x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (d:B->num->A) x j IN mm /\ d x j IN v /\
            d x j IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `j:num`] o
      MATCH_MP KUMMER_COORDINATES_IN_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `(rho:B->real) x`] o
    MATCH_MP KUMMER_COORDINATES_RADIUS_LE) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_LT th]) THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `(d:B->num->A) x j` o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP KUMMER_COORDINATES_VALUATION) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The radius of a quotient is the largest absolute value of a difference of *)
(* coordinates: the group law is additive in the coordinates modulo products *)
(* of radii, and the radii are below 1.                                      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COORDINATES_METRIC = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !x y a. x IN H /\ y IN H
                    ==> (rho(group_div J x y) <= a <=>
                         &0 <= a /\
                         !j. j < t
                             ==> abv(ring_sub k (d x j) (d y j)) <= a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `a:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `w:B = group_div J x y` THEN
  SUBGOAL_THEN `(w:B) IN H` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN group_carrier J /\ y IN group_carrier J`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul J (w:B) y = x` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC(GROUP_RULE `group_mul G (group_div G x y) y:A = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (abv:A->real)(ring_sub k ((d:B->num->A) x j)
                                     (ring_add k (d w j) (d y j))) <=
            rho w * rho y`
  (LABEL_TAC "add") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:B`; `y:B`; `j:num`] o
      MATCH_MP KUMMER_COORDINATES_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cx" o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cy"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cw"))) THEN
  SUBGOAL_THEN `rho w * rho y <= (rho:B->real) w` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (d:B->num->A) x j IN ring_carrier k /\
            d y j IN ring_carrier k /\ d w j IN ring_carrier k /\
            (abv:A->real)(d w j) <= rho w /\
            abv(ring_sub k (d x j) (ring_add k (d w j) (d y j))) <=
            rho w * rho y`
  (LABEL_TAC "all") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "cx" (MP_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "cy" (MP_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "cw" (MP_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "add" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "all" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k ((d:B->num->A) x j) (d y j) =
      ring_add k (ring_sub k (d x j) (ring_add k (d w j) (d y j)))
                 (d w j)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `xa IN ring_carrier r /\ ya IN ring_carrier r /\
        wa IN ring_carrier r
        ==> ring_sub r xa ya:A =
            ring_add r (ring_sub r xa (ring_add r wa ya)) wa`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dif")) THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `rho w * rho y < (rho:B->real) w` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(rho:B->real) w <= max a (rho w * rho y)` MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_LE th]) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "all" (MP_TAC o SPEC `j:num`) THEN
      REMOVE_THEN "dif" (MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(d:B->num->A) w j =
        ring_sub k (ring_sub k (d x j) (d y j))
                   (ring_sub k (d x j) (ring_add k (d w j) (d y j)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `xa IN ring_carrier r /\ ya IN ring_carrier r /\
          wa IN ring_carrier r
          ==> wa:A =
              ring_sub r (ring_sub r xa ya)
                         (ring_sub r xa (ring_add r wa ya))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A subset with the unit that is closed under quotients is a subgroup.      *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_QUOTIENT_CLOSED = prove
 (`!(G:A group) s.
        s SUBSET group_carrier G /\ group_id G IN s /\
        (!x y. x IN s /\ y IN s ==> group_div G x y IN s)
        ==> s subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[subgroup_of] THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN s ==> group_inv G x IN s` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G (x:A) = group_div G (group_id G) x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_MUL_LID; GROUP_INV];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G (x:A) y = group_div G x (group_inv G y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GROUP_INV_INV];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unit has radius 0; the balls of H are subgroups.                      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COORDINATES_RADIUS_ID = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> rho(group_id J) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  SUBGOAL_THEN `group_id J:B IN H` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_LE th]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o
      MATCH_MP KUMMER_COORDINATES_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o SPEC `group_id J:B` o
      MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
    ASM_SIMP_TAC[]]);;

let KUMMER_COORDINATES_BALL_SUBGROUP = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho a.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\ &0 <= a
        ==> {x | x IN H /\ rho x <= a} subgroup_of J`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  MATCH_MP_TAC SUBGROUP_OF_QUOTIENT_CLOSED THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP KUMMER_COORDINATES_RADIUS_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`; `a:real`] o
    MATCH_MP KUMMER_COORDINATES_METRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Radii against powers of lam: abv c <= (abv lam)^i exactly when c is lam^i *)
(* times an element of v; so the radius of x (of x / y) is at most           *)
(* (abv lam)^i exactly when the coordinates (their differences) are lam^i    *)
(* times elements of v.                                                      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COORDINATES_LAMBDA_POW = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !i. ring_pow k (ring_sub k z (ring_1 k)) i IN ring_carrier k /\
                ring_pow k (ring_sub k z (ring_1 k)) i IN v /\
                ~(ring_pow k (ring_sub k z (ring_1 k)) i = ring_0 k) /\
                abv(ring_pow k (ring_sub k z (ring_1 k)) i) =
                abv(ring_sub k z (ring_1 k)) pow i /\
                &0 < abv(ring_sub k z (ring_1 k)) pow i /\
                abv(ring_sub k z (ring_1 k)) pow i <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_LAMBDA) THEN
  X_GEN_TAC `i:num` THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ABSOLUTE_VALUE_POW; REAL_POW_LT;
               IN_SUBRING_POW] THEN
  MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC);;

let KUMMER_COORDINATES_LAMBDA_POW_LE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !c i. c IN ring_carrier k
                  ==> (abv c <= abv(ring_sub k z (ring_1 k)) pow i <=>
                       ?b. b IN v /\
                           c = ring_mul k
                                 (ring_pow k (ring_sub k z (ring_1 k)) i) b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `i:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `abv:A->real`; `v:A->bool`; `c:A`;
    `ring_pow k (ring_sub k z (ring_1 k)) i:A`]
   ABSOLUTE_VALUE_UNIT_BALL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP KUMMER_COORDINATES_UNIT_BALL));;

let KUMMER_COORDINATES_RADIUS_POW = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !x i. x IN H
                  ==> (rho x <= abv(ring_sub k z (ring_1 k)) pow i <=>
                       !j. j < t
                           ==> ?b. b IN v /\
                                   d x j =
                                   ring_mul k
                                    (ring_pow k (ring_sub k z (ring_1 k)) i)
                                    b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `i:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_LE th]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(j:num) < t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`(d:B->num->A) x j`; `i:num`] o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  ASM_SIMP_TAC[]);;

let KUMMER_COORDINATES_METRIC_POW = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> !x y i.
                x IN H /\ y IN H
                ==> (rho(group_div J x y) <=
                     abv(ring_sub k z (ring_1 k)) pow i <=>
                     !j. j < t
                         ==> ?b. b IN v /\
                                 ring_sub k (d x j) (d y j) =
                                 ring_mul k
                                  (ring_pow k (ring_sub k z (ring_1 k)) i)
                                  b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `i:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`x:B`; `y:B`;
           `(abv:A->real)(ring_sub k z (ring_1 k)) pow i`] o
    MATCH_MP KUMMER_COORDINATES_METRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(j:num) < t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`ring_sub k ((d:B->num->A) x j) (d y j)`; `i:num`] o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_SUB THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The action of the layer group: its clauses (kummer_layer_action_clause i, *)
(* i = 0 .. 3); it passes to the layers n f; an element acts by a            *)
(* homomorphism of H; the action of a composition.                           *)
(* ------------------------------------------------------------------------- *)

let kummer_layer_action_clause =
  let th = UNDISCH(fst(EQ_IMP_RULE(SPEC_ALL kummer_layer_action))) in
  let cjs = CONJUNCTS th in
  fun i -> GEN_ALL(DISCH_ALL(el i cjs));;

let KUMMER_LAYER_ACTION_LE = kummer_layer_action_clause 0;;
let KUMMER_LAYER_ACTION_COORDINATES = kummer_layer_action_clause 1;;
let KUMMER_LAYER_ACTION_MUL = kummer_layer_action_clause 2;;
let KUMMER_LAYER_ACTION_TORSION = kummer_layer_action_clause 3;;

let KUMMER_LAYER_ACTION_MONO = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f n act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\ 1 <= n
        ==> kummer_layer_action (k,mm) (p,n * f) (J,H) (t,d) act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KUMMER_CLAUSES_TAC [0; 1; 3] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  SUBGOAL_THEN
   `!s:A->A. s IN group_carrier(local_layer_group k mm p (n * f))
             ==> s IN group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `n:num`] LOCAL_LAYER_GROUP_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC
   `kummer_layer_action (k:A ring,mm) (p,f) (J:B group,H) (t,d) act` THEN
  REWRITE_TAC[kummer_layer_action] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`; MULT_EQ_0] THEN
    UNDISCH_TAC `1 <= n` THEN UNDISCH_TAC `1 <= f` THEN ARITH_TAC;
    ASM_SMT_TAC[]]);;

(* A theorem "setting /\ action ==> c" applied to the two assumptions.     *)

let KUMMER_USE_TAC th ttac =
  FIRST_ASSUM(fun c -> FIRST_ASSUM(fun l -> ttac(MATCH_MP th (CONJ c l))));;

let KUMMER_LAYER_ACTION_HOMOMORPHISM = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !s. s IN group_carrier(local_layer_group k mm p f)
                ==> act s (group_id J) = group_id J /\
                    (!x. x IN H ==> act s x IN H) /\
                    (!x. x IN H
                         ==> act s (group_inv J x) =
                             group_inv J (act s x)) /\
                    (!x y. x IN H /\ y IN H
                           ==> act s (group_mul J x y) =
                               group_mul J (act s x) (act s y)) /\
                    (!x y. x IN H /\ y IN H
                           ==> act s (group_div J x y) =
                               group_div J (act s x) (act s y)) /\
                    (!x n. x IN H
                           ==> act s (group_pow J x n) =
                               group_pow J (act s x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  KUMMER_CLAUSES_TAC [8; 9] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated J (H:B->bool),subgroup_generated J H)
     ((act:(A->A)->B->B) s)`
  MP_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `x:B`] o
        MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `x:B`; `y:B`] o
        MATCH_MP KUMMER_LAYER_ACTION_MUL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism] th)))) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED;
               GROUP_POW_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

let KUMMER_LAYER_ACTION_COMPOSE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> (!s s' x. s IN group_carrier(local_layer_group k mm p f) /\
                      s' IN group_carrier(local_layer_group k mm p f) /\
                      x IN H
                      ==> act (s o s') x = act s (act s' x)) /\
            (!x. x IN H ==> act I x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:A->A`; `s':A->A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) o (s':A->A) IN group_carrier(local_layer_group k mm p f)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`local_layer_group (k:A ring) mm p f`; `s:A->A`;
                     `s':A->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[LOCAL_LAYER_GROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `(act:(A->A)->B->B) s' x`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s':A->A`; `x:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(s:A->A) o (s':A->A)`; `x:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP KUMMER_COORDINATES_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(I:A->A) IN group_carrier(local_layer_group k mm p f)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `local_layer_group (k:A ring) mm p f` GROUP_ID) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`I:A->A`; `x:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP KUMMER_COORDINATES_INJECTIVE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the layer group: a ring homomorphism of k that keeps v and  *)
(* mm, fixes the layer field and the powers of lam, with its inverse.        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_GROUP_ELEMENT = prove
 (`!(k:A ring) v mm p f z s.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p /\
        s IN group_carrier(local_layer_group k mm p f)
        ==> ring_homomorphism (k,k) s /\
            (!x. x IN ring_carrier k ==> s x IN ring_carrier k) /\
            (!x. x IN v ==> s x IN v) /\
            (!x. x IN ring_carrier k ==> (s x IN v <=> x IN v)) /\
            (!x. x IN ring_carrier k ==> (s x IN mm <=> x IN mm)) /\
            (!x. x IN local_layer_field k mm p f ==> s x = x) /\
            s (ring_sub k z (ring_1 k)) = ring_sub k z (ring_1 k) /\
            (!i. s (ring_pow k (ring_sub k z (ring_1 k)) i) =
                 ring_pow k (ring_sub k z (ring_1 k)) i) /\
            inverse s IN group_carrier(local_layer_group k mm p f) /\
            inverse s o s = I /\ s o inverse s = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `s:A->A`] LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN local_layer_field k mm p f ==> s x = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier k ==> (s x IN v <=> x IN v)) /\
    (!x:A. x IN ring_carrier k ==> (s x IN mm <=> x IN mm))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `s:A->A`]
      QBAR_DECOMPOSITION_GROUP_STABLE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`;
                     `f:num`; `s:A->A`] LOCAL_LAYER_GROUP_DECOMPOSITION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`local_layer_group (k:A ring) mm p f`; `s:A->A`]
    GROUP_INV) THEN
  MP_TAC(ISPECL [`local_layer_group (k:A ring) mm p f`; `s:A->A`]
    GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`local_layer_group (k:A ring) mm p f`; `s:A->A`]
    GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[LOCAL_LAYER_GROUP] THEN SIMP_TAC[]);;

(* The facts on an element of the layer group, from the setting.             *)

let KUMMER_LAYER_ELEMENT = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !s. s IN group_carrier(local_layer_group k mm p f)
                ==> ring_homomorphism (k,k) s /\
                    (!x. x IN ring_carrier k ==> s x IN ring_carrier k) /\
                    (!x. x IN v ==> s x IN v) /\
                    (!x. x IN ring_carrier k ==> (s x IN v <=> x IN v)) /\
                    (!x. x IN ring_carrier k ==> (s x IN mm <=> x IN mm)) /\
                    (!x. x IN local_layer_field k mm p f ==> s x = x) /\
                    s (ring_sub k z (ring_1 k)) = ring_sub k z (ring_1 k) /\
                    (!i. s (ring_pow k (ring_sub k z (ring_1 k)) i) =
                         ring_pow k (ring_sub k z (ring_1 k)) i) /\
                    inverse s IN
                    group_carrier(local_layer_group k mm p f) /\
                    inverse s o s = I /\ s o inverse s = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC LOCAL_LAYER_GROUP_ELEMENT THEN
  KUMMER_CLAUSES_TAC [0; 1; 3; 6; 7] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fixed points of the layer group are the points with coordinates in    *)
(* the layer field; they form a subgroup.                                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FIXED_COORDINATES = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !x. x IN kummer_fixed (k,mm) (p,f) (H,act) <=>
                x IN H /\
                !j. j < t ==> d x j IN local_layer_field k mm p f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM; local_layer_field;
              IN_FIXED_FIELD] THEN
  ASM_CASES_TAC `(x:B) IN H` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "bd" o CONJUNCT2 o CONJUNCT2) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REMOVE_THEN "bd" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `x:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN(LABEL_TAC "fx") THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `x:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "co")) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP KUMMER_COORDINATES_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "co" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "fx" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

let KUMMER_FIXED_SUBGROUP = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> kummer_fixed (k,mm) (p,f) (H,act) subgroup_of J /\
            kummer_fixed (k,mm) (p,f) (H,act) SUBSET H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [8; 9] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[kummer_fixed; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_QUOTIENT_CLOSED THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; SUBGROUP_OF_IMP_SUBSET];
    REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM
      (MP_TAC o SPEC `s:A->A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM
      (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`] o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The layer group keeps the balls of radius (abv lam)^i.                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LAYER_ACTION_RADIUS_LE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !s x i. s IN group_carrier(local_layer_group k mm p f) /\
                    x IN H /\
                    rho x <= abv(ring_sub k z (ring_1 k)) pow i
                    ==> rho(act s x) <= abv(ring_sub k z (ring_1 k)) pow i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:A->A`; `x:B`; `i:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `x:B`] o
    MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "co")) THEN
  UNDISCH_TAC
   `(rho:B->real) x <= abv(ring_sub k z (ring_1 k):A) pow i` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_POW th]) THEN
  DISCH_THEN(LABEL_TAC "dv") THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REMOVE_THEN "dv" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(s:A->A) b` THEN
  KUMMER_USE_TAC KUMMER_LAYER_ELEMENT (MP_TAC o SPEC `s:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "co" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`ring_pow k (ring_sub k z (ring_1 k)) i:A`; `b:A`]
      (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The layer field in the setting; the levels by coordinates: x lies in the  *)
(* level i exactly when its coordinates are lam^i times elements of the      *)
(* valuation ring of the layer.                                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LAYER_FIELD = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> local_layer_field k mm p f subfield_of k /\
            local_layer_field k mm p f SUBSET ring_carrier k /\
            (!i. ring_pow k (ring_sub k z (ring_1 k)) i IN
                 local_layer_field k mm p f) /\
            (!c. c IN mm /\ c IN local_layer_field k mm p f
                 ==> ?b. b IN v /\ b IN local_layer_field k mm p f /\
                         c = ring_mul k (ring_sub k z (ring_1 k)) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KUMMER_CLAUSES_TAC [0; 1; 3; 6; 7] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC LOCAL_LAYER_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[]);;

let KUMMER_LEVEL_COORDINATES = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !x i. x IN kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i <=>
                  x IN H /\
                  !j. j < t
                      ==> ?c. c IN v /\ c IN local_layer_field k mm p f /\
                              d x j =
                              ring_mul k
                               (ring_pow k (ring_sub k z (ring_1 k)) i) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:B`; `i:num`] THEN
  REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN
  KUMMER_USE_TAC KUMMER_FIXED_COORDINATES (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(x:B) IN H` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_POW th]) THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inF") (LABEL_TAC "dv")) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "inF" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REMOVE_THEN "dv" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(b:A) IN ring_carrier k /\ (d:B->num->A) x j IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `b:A = ring_div k ((d:B->num->A) x j)
                       (ring_pow k (ring_sub k z (ring_1 k)) i)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "cv") THEN CONJ_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "cv" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The levels are subgroups, decreasing in i; the level 1 is the group of    *)
(* all fixed points.                                                         *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LEVEL_SUBGROUP = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !i. kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i
                subgroup_of J /\
                kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i SUBSET
                kummer_fixed (k,mm) (p,f) (H,act) /\
                kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i SUBSET H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> r) /\ p ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[kummer_level; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act) i =
    kummer_fixed (k,mm) (p,f) (H,act) INTER
    {x | x IN H /\ rho x <= abv(ring_sub k z (ring_1 k)) pow i}`
  SUBST1_TAC THENL
   [REWRITE_TAC[kummer_level; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`; `p:num`; `z:A`;
    `J:B group`; `H:B->bool`; `t:num`; `d:B->num->A`; `rho:B->real`;
    `(abv:A->real)(ring_sub k z (ring_1 k)) pow i`]
   KUMMER_COORDINATES_BALL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  SIMP_TAC[REAL_LT_IMP_LE]);;

let KUMMER_LEVEL_MONO = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !i i'. i <= i'
                   ==> kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i' SUBSET
                       kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `i':num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_LAMBDA) THEN
  REWRITE_TAC[kummer_level; SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abv:A->real)(ring_sub k z (ring_1 k)) pow i'` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let KUMMER_LEVEL_1 = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> kummer_level (k,mm,abv) (p,z,f) (H,rho,act) 1 =
            kummer_fixed (k,mm) (p,f) (H,act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  KUMMER_USE_TAC KUMMER_LEVEL_COORDINATES (fun th -> REWRITE_TAC[th]) THEN
  KUMMER_USE_TAC KUMMER_FIXED_COORDINATES (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(x:B) IN H` THEN ASM_REWRITE_TAC[] THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(j:num) < t` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_SIMP_TAC[RING_POW_1];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP KUMMER_COORDINATES_IN_IDEAL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the layer field that is lam^i times an element of v is      *)
(* lam^i times an element of the valuation ring of the layer; the quotient   *)
(* of two fixed points lies in the level i exactly when the differences of   *)
(* their coordinates are lam^i times elements of that ring.                  *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LAYER_FIELD_MULTIPLE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !c0 i.
              c0 IN local_layer_field k mm p f
              ==> ((?b. b IN v /\
                        c0 = ring_mul k
                               (ring_pow k (ring_sub k z (ring_1 k)) i) b) <=>
                   (?c. c IN v /\ c IN local_layer_field k mm p f /\
                        c0 = ring_mul k
                               (ring_pow k (ring_sub k z (ring_1 k)) i) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c0:A`; `i:num`] THEN DISCH_TAC THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k /\ (c0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `b:A = ring_div k c0 (ring_pow k (ring_sub k z (ring_1 k)) i)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
  ASM_REWRITE_TAC[]);;

let KUMMER_LEVEL_DIV = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !x y i.
              x IN kummer_fixed (k,mm) (p,f) (H,act) /\
              y IN kummer_fixed (k,mm) (p,f) (H,act)
              ==> (group_div J x y IN
                   kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i <=>
                   !j. j < t
                       ==> ?c. c IN v /\ c IN local_layer_field k mm p f /\
                               ring_sub k (d x j) (d y j) =
                               ring_mul k
                                (ring_pow k (ring_sub k z (ring_1 k)) i) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `i:num`] THEN STRIP_TAC THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `group_div J (x:B) y IN kummer_fixed (k:A ring,mm) (p,f) (H,act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(x:B) IN H /\ y IN H` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP KUMMER_COORDINATES_METRIC_POW th]) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(j:num) < t` THEN ASM_REWRITE_TAC[] THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD_MULTIPLE MATCH_MP_TAC THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD (ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:B) IN kummer_fixed (k:A ring,mm) (p,f) (H,act)` THEN
  UNDISCH_TAC `(y:B) IN kummer_fixed (k:A ring,mm) (p,f) (H,act)` THEN
  KUMMER_USE_TAC KUMMER_FIXED_COORDINATES (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The powers of the maximal ideal of the valuation ring O_f of a layer: the *)
(* i-th power is lam^i O_f; it lies in mm for i >= 1; two elements of O_f    *)
(* have the same coset exactly when their difference lies in it.             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_IDEAL_POW = prove
 (`!(k:A ring) v mm p f z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p
        ==> (!i c0. c0 IN ideal_pow (local_layer_ring k v mm p f)
                            (mm INTER local_layer_field k mm p f) i <=>
                    ?c. c IN v /\ c IN local_layer_field k mm p f /\
                        c0 = ring_mul k
                              (ring_pow k (ring_sub k z (ring_1 k)) i) c) /\
            (!i c0. 1 <= i /\
                    c0 IN ideal_pow (local_layer_ring k v mm p f)
                            (mm INTER local_layer_field k mm p f) i
                    ==> c0 IN mm) /\
            (!i c1 c2.
                c1 IN v /\ c1 IN local_layer_field k mm p f /\
                c2 IN v /\ c2 IN local_layer_field k mm p f
                ==> (ring_coset (local_layer_ring k v mm p f)
                       (ideal_pow (local_layer_ring k v mm p f)
                          (mm INTER local_layer_field k mm p f) i) c1 =
                     ring_coset (local_layer_ring k v mm p f)
                       (ideal_pow (local_layer_ring k v mm p f)
                          (mm INTER local_layer_field k mm p f) i) c2 <=>
                     ring_sub k c1 c2 IN
                     ideal_pow (local_layer_ring k v mm p f)
                          (mm INTER local_layer_field k mm p f) i)) /\
            (!i c0. c0 IN ideal_pow (local_layer_ring k v mm p f)
                            (mm INTER local_layer_field k mm p f) i
                    ==> c0 IN v /\ c0 IN local_layer_field k mm p f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_RING_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MATCH_MP_TAC(TAUT `q /\ r /\ s /\ p ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`local_layer_ring (k:A ring) v mm p f`;
      `mm INTER local_layer_field (k:A ring) mm p f`; `1`; `i:num`]
     IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`local_layer_ring (k:A ring) v mm p f`;
      `ideal_pow (local_layer_ring (k:A ring) v mm p f)
                 (mm INTER local_layer_field k mm p f) i`;
      `c1:A`; `c2:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_INTER; LOCAL_LAYER_RING];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`local_layer_ring (k:A ring) v mm p f`;
      `mm INTER local_layer_field (k:A ring) mm p f`; `i:num`]
     RING_IDEAL_IDEAL_POW) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z (ring_1 k):A IN
    ring_carrier(local_layer_ring k v mm p f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  UNDISCH_THEN
   `ideal_generated (local_layer_ring (k:A ring) v mm p f)
                    {ring_sub k z (ring_1 k)} =
    mm INTER local_layer_field k mm p f`
   (SUBST1_TAC o SYM) THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `c0:A`] THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEAL_GENERATED_SING_ALT; RING_POW] THEN
  ASM_REWRITE_TAC[LOCAL_LAYER_RING; IN_ELIM_THM; IN_INTER] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The count: the quotient of the level a by the level a + n has q^(n t)     *)
(* elements, q = p^f. A transversal: for every t-tuple of cosets of          *)
(* lam^(a+n) O_f in lam^a O_f the point whose coordinates are chosen         *)
(* representatives of the cosets.                                            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LEVEL_QUOTIENT_SIZE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !a n. 1 <= a
                  ==> group_carrier
                       (quotient_group
                         (subgroup_generated J
                           (kummer_level (k,mm,abv) (p,z,f) (H,rho,act) a))
                         (kummer_level (k,mm,abv) (p,z,f) (H,rho,act)
                                       (a + n)))
                      HAS_SIZE (p EXP f) EXP (n * t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `n:num`] THEN DISCH_TAC THEN
  KUMMER_CLAUSES_TAC [0; 1; 3; 6; 7; 8; 9] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_SUBGROUP (fun th ->
    STRIP_ASSUME_TAC(SPEC `a:num` th) THEN
    STRIP_ASSUME_TAC(SPEC `a + n:num` th)) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_MONO
   (MP_TAC o SPECL [`a:num`; `a + n:num`]) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  KUMMER_USE_TAC KUMMER_LEVEL_COORDINATES (fun th ->
    let th1,th2 = EQ_IMP_RULE(SPEC_ALL th) in
    LABEL_TAC "lc1" (GENL [`x:B`; `i:num`] th1) THEN
    LABEL_TAC "lc2" (GENL [`x:B`; `i:num`] th2)) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_DIV (LABEL_TAC "ld") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th1,th2 = EQ_IMP_RULE(SPEC_ALL(CONJUNCT1 th)) in
    LABEL_TAC "ip1" (GENL [`i:num`; `c0:A`] th1) THEN
    LABEL_TAC "ip2" (GENL [`i:num`; `c0:A`] th2) THEN
    LABEL_TAC "im" (CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "ic" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    LABEL_TAC "iv" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_RING_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_RING_RESIDUE_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `la = kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act) a` THEN
  ABBREV_TAC
   `lb = kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act)
                      (a + n)` THEN
  ABBREV_TAC `rf = local_layer_ring (k:A ring) v mm p f` THEN
  ABBREV_TAC `mf = mm INTER local_layer_field (k:A ring) mm p f` THEN
  ABBREV_TAC `ia = ideal_pow (rf:A ring) mf a` THEN
  ABBREV_TAC `ib = ideal_pow (rf:A ring) mf (a + n)` THEN
  ABBREV_TAC `qs = IMAGE (ring_coset (rf:A ring) ib) ia` THEN
  SUBGOAL_THEN `(qs:(A->bool)->bool) HAS_SIZE (p EXP f) EXP n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rf:A ring`; `mf:A->bool`; `a:num`; `n:num`]
      CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_carrier(quotient_ring (rf:A ring) mf) HAS_SIZE p EXP f` THEN
    SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  ABBREV_TAC
   `ix = {gq:num->A->bool |
          (!x. x IN {j | j < t} ==> gq x IN qs) /\
          (!x. ~(x IN {j | j < t}) ==> gq x = {})}` THEN
  SUBGOAL_THEN `(ix:(num->A->bool)->bool) HAS_SIZE (p EXP f) EXP (n * t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ix" THEN REWRITE_TAC[GSYM EXP_EXP] THEN
    MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `rp = \q:A->bool. @c:A. c IN ia /\ ring_coset (rf:A ring) ib c = q` THEN
  SUBGOAL_THEN
   `!q:A->bool. q IN qs
                ==> (rp q:A) IN ia /\ ring_coset (rf:A ring) ib (rp q) = q`
  (LABEL_TAC "rp") THENL
   [X_GEN_TAC `q:A->bool` THEN EXPAND_TAC "qs" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "rp" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gq:num->A->bool.
        gq IN ix
        ==> ?x:B. x IN la /\ !j. j < t ==> (d:B->num->A) x j = rp (gq j)`
  MP_TAC THENL
   [X_GEN_TAC `gq:num->A->bool` THEN EXPAND_TAC "ix" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < t ==> (rp ((gq:num->A->bool) j):A) IN ia`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "rp" (MP_TAC o SPEC `(gq:num->A->bool) j`) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `\j:num. (rp ((gq:num->A->bool) j):A)` o
      MATCH_MP KUMMER_COORDINATES_SURJECTIVE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "im"
       (MP_TAC o SPECL [`a:num`; `rp ((gq:num->A->bool) j):A`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    KUMMER_INST_TAC "lc2" [`x:B`; `a:num`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ip1"
     (MP_TAC o SPECL [`a:num`; `rp ((gq:num->A->bool) j):A`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `fq:(num->A->bool)->B` (LABEL_TAC "fq")) THEN
  SUBGOAL_THEN
   `!gq:num->A->bool.
        gq IN ix
        ==> (fq gq:B) IN la /\ fq gq IN H /\
            fq gq IN kummer_fixed (k:A ring,mm) (p,f) (H,act) /\
            (!j. j < t ==> gq j IN qs)`
  (LABEL_TAC "fx") THENL
   [X_GEN_TAC `gq:num->A->bool` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "fq" [`gq:num->A->bool`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [KUMMER_SUBSET_TAC `(la:B->bool) SUBSET H`;
      KUMMER_SUBSET_TAC
       `(la:B->bool) SUBSET kummer_fixed (k:A ring,mm) (p,f) (H,act)`;
      UNDISCH_TAC `(gq:num->A->bool) IN ix` THEN EXPAND_TAC "ix" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated J (la:B->bool)`; `lb:B->bool`;
    `fq:(num->A->bool)->B`; `ix:(num->A->bool)->bool`;
    `(p EXP f) EXP (n * t)`] HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated J (la:B->bool)) = la`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                 ABELIAN_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `gq:num->A->bool` THEN DISCH_TAC THEN
    USE_THEN "fx" (MP_TAC o SPEC `gq:num->A->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ABBREV_TAC
     `g0 = \j:num. if j < t
                   then ring_coset (rf:A ring) ib ((d:B->num->A) x j)
                   else {}` THEN
    SUBGOAL_THEN `(x:B) IN kummer_fixed (k:A ring,mm) (p,f) (H,act)`
    ASSUME_TAC THENL
     [KUMMER_SUBSET_TAC
       `(la:B->bool) SUBSET kummer_fixed (k:A ring,mm) (p,f) (H,act)`;
      ALL_TAC] THEN
    KUMMER_INST_TAC "lc1" [`x:B`; `a:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xc")) THEN
    SUBGOAL_THEN `!j. j < t ==> (d:B->num->A) x j IN ia`
    (LABEL_TAC "xi") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      KUMMER_INST_TAC "ip2" [`a:num`; `(d:B->num->A) x j`] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REMOVE_THEN "xc" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g0:num->A->bool) IN ix` ASSUME_TAC THENL
     [EXPAND_TAC "ix" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXPAND_TAC "g0" THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "qs" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `g0:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
    KUMMER_INST_TAC "fx" [`g0:num->A->bool`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "fq" [`g0:num->A->bool`] THEN
    DISCH_THEN(LABEL_TAC "f0") THEN
    KUMMER_INST_TAC "ld"
     [`x:B`; `(fq:(num->A->bool)->B) g0`; `a + n:num`] THEN
    DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "rp" (MP_TAC o SPEC `(g0:num->A->bool) j`) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "f0" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    KUMMER_INST_TAC "ip1"
     [`a + n:num`;
      `ring_sub k ((d:B->num->A) x j)
                  (rp ((g0:num->A->bool) j)):A`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "iv" (fun th ->
      MP_TAC(SPECL [`a:num`; `(d:B->num->A) x j`] th) THEN
      MP_TAC(SPECL [`a:num`; `rp ((g0:num->A->bool) j):A`] th)) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    KUMMER_INST_TAC "ic"
     [`a + n:num`; `(d:B->num->A) x j`; `rp ((g0:num->A->bool) j):A`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "g0" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:num->A->bool`; `g2:num->A->bool`] THEN
  STRIP_TAC THEN
  KUMMER_INST_TAC "fx" [`g1:num->A->bool`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "fx" [`g2:num->A->bool`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "fq" [`g1:num->A->bool`] THEN
  DISCH_THEN(LABEL_TAC "f1") THEN
  KUMMER_INST_TAC "fq" [`g2:num->A->bool`] THEN
  DISCH_THEN(LABEL_TAC "f2") THEN
  KUMMER_INST_TAC "ld"
   [`(fq:(num->A->bool)->B) g1`; `(fq:(num->A->bool)->B) g2`;
    `a + n:num`] THEN
  DISCH_THEN(LABEL_TAC "dj") THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `(j:num) < t` THENL
   [ALL_TAC;
    UNDISCH_TAC `(g1:num->A->bool) IN ix` THEN
    UNDISCH_TAC `(g2:num->A->bool) IN ix` THEN
    EXPAND_TAC "ix" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]] THEN
  REMOVE_THEN "rp" (fun th ->
    MP_TAC(SPEC `(g1:num->A->bool) j` th) THEN
    MP_TAC(SPEC `(g2:num->A->bool) j` th)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REMOVE_THEN "iv" (fun th ->
    MP_TAC(SPECL [`a:num`; `rp ((g1:num->A->bool) j):A`] th) THEN
    MP_TAC(SPECL [`a:num`; `rp ((g2:num->A->bool) j):A`] th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  KUMMER_INST_TAC "ic"
   [`a + n:num`; `rp ((g1:num->A->bool) j):A`;
    `rp ((g2:num->A->bool) j):A`] THEN
  DISCH_THEN SUBST1_TAC THEN
  KUMMER_INST_TAC "ip2"
   [`a + n:num`;
    `ring_sub k (rp ((g1:num->A->bool) j))
                (rp ((g2:num->A->bool) j)):A`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REMOVE_THEN "dj" (MP_TAC o SPEC `j:num`) THEN
  REMOVE_THEN "f1" (MP_TAC o SPEC `j:num`) THEN
  REMOVE_THEN "f2" (MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-th powers of the level 2 are the level p + 1: a point x <> 1 of     *)
(* radius below abv lam has rho (x^p) = abv p * rho x, and a point of the    *)
(* level p + 1 has exactly one p-th root of radius below abv lam, which is   *)
(* therefore fixed by the layer group. The level 2 has no element <> 1       *)
(* killed by p.                                                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_LEVEL_POW = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> {group_pow J x p | x |
             x IN kummer_level (k,mm,abv) (p,z,f) (H,rho,act) 2} =
            kummer_level (k,mm,abv) (p,z,f) (H,rho,act) (p + 1)`,
  let lemma0 = prove
   (`!r:real. &0 < r /\ r < &1 ==> r pow 2 < r`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[])
  and lemma1 = prove
   (`!(r:real) y p.
        &0 < r /\ ~(p = 0) /\ y <= r pow 2
        ==> r pow (p - 1) * y <= r pow (p + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:real) pow (p + 1) = r pow (p - 1) * r pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]])
  and lemma2 = prove
   (`!(r:real) b p.
        &0 < r /\ r < &1 /\ b <= r pow (p + 1) ==> b < r pow p`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(r:real) pow (p + 1)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT])
  and lemma3 = prove
   (`!(r:real) a b p.
        &0 < r /\ ~(p = 0) /\ b <= r pow (p + 1) /\
        a * r pow (p - 1) = b
        ==> a <= r pow 2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:real`; `(r:real) pow 2`; `(r:real) pow (p - 1)`]
      REAL_LE_RMUL_EQ) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_POW_ADD] THEN
    SUBGOAL_THEN `2 + p - 1 = p + 1` SUBST1_TAC THENL
     [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_LAMBDA) THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:B = group_id J` THENL
     [ASM_REWRITE_TAC[GROUP_POW_ID] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP KUMMER_COORDINATES_RADIUS_ID) THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN H` ASSUME_TAC THENL
     [KUMMER_SUBSET_TAC
       `kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act) SUBSET H`;
      ALL_TAC] THEN
    MP_TAC(SPEC `(abv:A->real)(ring_sub k z (ring_1 k))` lemma0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(abv:A->real)(ring_sub k z (ring_1 k))`;
                  `(rho:B->real) x`; `p:num`] lemma1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o
      MATCH_MP KUMMER_COORDINATES_POW_SMALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_THEN
     `(abv:A->real)(ring_sub k z (ring_1 k)) pow (p - 1) =
      abv(ring_of_num k p)`
     (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN H` ASSUME_TAC THENL
   [KUMMER_SUBSET_TAC
     `kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act) SUBSET H`;
    ALL_TAC] THEN
  MP_TAC(SPEC `(abv:A->real)(ring_sub k z (ring_1 k))` lemma0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    MATCH_MP KUMMER_COORDINATES_SMALL_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) (LABEL_TAC "uq")) THEN
  SUBGOAL_THEN
   `(rho:B->real) w <= abv(ring_sub k z (ring_1 k):A) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC lemma3 THEN
    MAP_EVERY EXISTS_TAC [`(rho:B->real) y`; `p:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  REMOVE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM
   (MP_TAC o SPEC `s:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `w:B` (el 1 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`w:B`; `p:num`] (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `(y:B) IN kummer_fixed (k:A ring,mm) (p,f) (H,act)` THEN
    REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(abv:A->real)(ring_sub k z (ring_1 k)) pow 2` THEN
    ASM_REWRITE_TAC[] THEN
    KUMMER_USE_TAC KUMMER_LAYER_ACTION_RADIUS_LE MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let KUMMER_LEVEL_TORSION_FREE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> !x. x IN kummer_level (k,mm,abv) (p,z,f) (H,rho,act) 2 /\
                group_pow J x p = group_id J
                ==> x = group_id J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_LAMBDA) THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `(x:B) IN H` ASSUME_TAC THENL
   [KUMMER_SUBSET_TAC
     `kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act) SUBSET H`;
    ALL_TAC] THEN
  ASM_CASES_TAC `x:B = group_id J` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_TORSION_RADIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(abv:A->real)(ring_sub k z (ring_1 k)) pow 2 <
    abv(ring_sub k z (ring_1 k))`
  MP_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The index: the fixed points modulo their p-th powers have                 *)
(* p^t q^((p-1) t) elements, q = p^f (ABELIAN_GROUP_POWERS_INDEX with the    *)
(* level 2, whose p-th powers are the level p + 1 and which has no element   *)
(* <> 1 killed by p; the elements killed by p are fixed).                    *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FIXED_INDEX = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> group_carrier
             (quotient_group
               (subgroup_generated J (kummer_fixed (k,mm) (p,f) (H,act)))
               {group_pow J x p | x |
                x IN kummer_fixed (k,mm) (p,f) (H,act)})
            HAS_SIZE p EXP t * (p EXP f) EXP ((p - 1) * t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [1; 8; 9] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  KUMMER_USE_TAC KUMMER_LEVEL_SUBGROUP (fun th ->
    STRIP_ASSUME_TAC(SPEC `2` th) THEN
    STRIP_ASSUME_TAC(SPEC `p + 1` th)) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_MONO (MP_TAC o SPECL [`2`; `p + 1`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; DISCH_TAC] THEN
  KUMMER_USE_TAC KUMMER_LEVEL_POW (LABEL_TAC "pw") THEN
  KUMMER_USE_TAC KUMMER_LEVEL_TORSION_FREE (LABEL_TAC "tf") THEN
  FIRST_ASSUM(LABEL_TAC "ts" o MATCH_MP KUMMER_COORDINATES_TORSION_SIZE) THEN
  FIRST_ASSUM(LABEL_TAC "tx" o MATCH_MP KUMMER_LAYER_ACTION_TORSION) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_QUOTIENT_SIZE (fun th ->
    MP_TAC(SPECL [`1`; `p:num`] th) THEN
    MP_TAC(SPECL [`2`; `p - 1`] th)) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_1 (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `2 + p - 1 = p + 1 /\ 1 + p = p + 1`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= 2`] THEN
  DISCH_THEN(LABEL_TAC "s2") THEN DISCH_THEN(LABEL_TAC "s1") THEN
  ABBREV_TAC `kf = kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act)` THEN
  ABBREV_TAC
   `l2 = kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act) 2` THEN
  ABBREV_TAC
   `lp = kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act)
                      (p + 1)` THEN
  SUBGOAL_THEN
   `abelian_group (subgroup_generated J (kf:B->bool)) /\
    (lp:B->bool) subgroup_of subgroup_generated J kf /\
    (l2:B->bool) subgroup_of subgroup_generated J kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{group_pow J x p | x | x IN kf} subgroup_of
    subgroup_generated J (kf:B->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{group_pow J (x:B) p | x | x IN kf} =
      IMAGE (\x. group_pow (subgroup_generated J kf) x p)
            (group_carrier(subgroup_generated J (kf:B->bool)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `subgroup_generated J (kf:B->bool)` THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING;
                   CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated J (kf:B->bool)`; `l2:B->bool`; `lp:B->bool`;
    `p:num`] ABELIAN_GROUP_POWERS_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED;
                    CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "s1" MP_TAC THEN SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  DISCH_THEN(LABEL_TAC "ci") THEN
  REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_QUOTIENT_GROUP_MONO THEN
    EXISTS_TAC `lp:B->bool` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN CONJ_TAC THENL
     [USE_THEN "pw" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B` THEN
      REWRITE_TAC[] THEN
      KUMMER_SUBSET_TAC `(l2:B->bool) SUBSET kf`;
      USE_THEN "s1" MP_TAC THEN SIMP_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  USE_THEN "ci" SUBST1_TAC THEN BINOP_TAC THENL
   [SUBGOAL_THEN
     `{x:B | x IN kf /\ group_pow J x p = group_id J} =
      {u | u IN H /\ group_pow J u p = group_id J}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `u:B` THEN
      ASM_CASES_TAC `group_pow J (u:B) p = group_id J` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THENL
       [DISCH_TAC THEN KUMMER_SUBSET_TAC `(kf:B->bool) SUBSET H`;
        DISCH_TAC THEN EXPAND_TAC "kf" THEN
        REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
        USE_THEN "tx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      USE_THEN "ts" MP_TAC THEN SIMP_TAC[HAS_SIZE]];
    USE_THEN "s2" MP_TAC THEN SIMP_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th powers of a subgroup of an abelian group form a subgroup; a      *)
(* quotient group with n elements has a transversal of n elements.           *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUBGROUP_POWERS = prove
 (`!(G:A group) h n.
        abelian_group G /\ h subgroup_of G
        ==> {group_pow G x n | x | x IN h} subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{group_pow G (x:A) n | x | x IN h} = IMAGE (\x. group_pow G x n) h`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:A group` THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING]);;

let QUOTIENT_GROUP_TRANSVERSAL_EXISTS = prove
 (`!(G:A group) n k.
        n normal_subgroup_of G /\
        group_carrier(quotient_group G n) HAS_SIZE k
        ==> ?reps. reps HAS_SIZE k /\ reps SUBSET group_carrier G /\
                   (!x. x IN group_carrier G
                        ==> ?a. a IN reps /\ group_div G x a IN n) /\
                   (!a a'. a IN reps /\ a' IN reps /\
                           group_div G a a' IN n
                           ==> a = a')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(quotient_group G (n:A->bool))
        ==> ?x. x IN group_carrier G /\ right_coset G n x = c`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A->bool)->A` (LABEL_TAC "r")) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> right_coset G n x IN group_carrier(quotient_group G n)`
  (LABEL_TAC "q") THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (r:(A->bool)->A) (group_carrier(quotient_group G n))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `right_coset G n (x:A)` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[RIGHT_COSET_EQ];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `c':A->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Representatives: a set of p^t q^((p-1) t) fixed points such that every    *)
(* fixed point is exactly one of them times the p-th power of a fixed point. *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FIXED_POWERS = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> abelian_group
             (subgroup_generated J (kummer_fixed (k,mm) (p,f) (H,act))) /\
            group_carrier
             (subgroup_generated J (kummer_fixed (k,mm) (p,f) (H,act))) =
            kummer_fixed (k,mm) (p,f) (H,act) /\
            {group_pow J x p | x | x IN kummer_fixed (k,mm) (p,f) (H,act)}
            normal_subgroup_of
            subgroup_generated J (kummer_fixed (k,mm) (p,f) (H,act))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [8; 9] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  ABBREV_TAC `kf = kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act)` THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  MP_TAC(ISPECL [`subgroup_generated J (kf:B->bool)`; `kf:B->bool`; `p:num`]
    ABELIAN_GROUP_SUBGROUP_POWERS) THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

let KUMMER_FIXED_REPRESENTATIVES = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> ?reps.
              reps HAS_SIZE (p EXP t * (p EXP f) EXP ((p - 1) * t)) /\
              reps SUBSET kummer_fixed (k,mm) (p,f) (H,act) /\
              (!x. x IN kummer_fixed (k,mm) (p,f) (H,act)
                   ==> ?a w. a IN reps /\
                             w IN kummer_fixed (k,mm) (p,f) (H,act) /\
                             x = group_mul J a (group_pow J w p)) /\
              (!a a' w. a IN reps /\ a' IN reps /\
                        w IN kummer_fixed (k,mm) (p,f) (H,act) /\
                        a = group_mul J a' (group_pow J w p)
                        ==> a = a')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [8; 9] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  KUMMER_USE_TAC KUMMER_FIXED_POWERS STRIP_ASSUME_TAC THEN
  KUMMER_USE_TAC KUMMER_FIXED_INDEX ASSUME_TAC THEN
  ABBREV_TAC `kf = kummer_fixed (k:A ring,mm) (p,f) (H:B->bool,act)` THEN
  SUBGOAL_THEN `!y:B. y IN kf ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> concl th = `(kf:B->bool) subgroup_of J`)) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated J (kf:B->bool)`;
    `{group_pow J (x:B) p | x | x IN kf}`;
    `p EXP t * (p EXP f) EXP ((p - 1) * t)`]
   QUOTIENT_GROUP_TRANSVERSAL_EXISTS) THEN
  ASM_REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `reps:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sj") (LABEL_TAC "ij")))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y:B. y IN reps ==> y IN kf` ASSUME_TAC THENL
   [UNDISCH_TAC `(reps:B->bool) SUBSET kf` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "sj" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `w:B`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`J:B group`; `x:B`; `a:B`; `group_pow J (w:B) p`]
      ABELIAN_GROUP_DIV_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW];
    MAP_EVERY X_GEN_TAC [`a:B`; `a':B`; `w:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    REMOVE_THEN "ij" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`J:B group`; `a:B`; `a':B`; `group_pow J (w:B) p`]
      ABELIAN_GROUP_DIV_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_kummer_coords_saved_interface;;
type_invention_error := mg_cover_kummer_coords_saved_tie;;
