(* ========================================================================= *)
(* Field automorphisms of the complex numbers acting on the values of        *)
(* functions on a finite set with an action of GL2 of Z/m, and the real      *)
(* characters of GL2 of a finite field.                                      *)
(*                                                                           *)
(* 1. A ring endomorphism of the complex numbers commutes with finite sums.  *)
(*    MGSR_CLASS_SUM: for a finite family of functions v i with systems of   *)
(*    values ev i p (p in P) and a set W of functions closed under linear    *)
(*    combinations, if all combinations of the v i with coefficients the     *)
(*    products of the ev i p along lists lie in W, then so does the sum of   *)
(*    the v i over the i with one system (for W = {0}: Dedekind's            *)
(*    independence of characters).                                           *)
(* 2. For a pair sg, sg' of inverse field automorphisms of the complex       *)
(*    numbers the map ph |-> sg o ph carries submodules of the functions on  *)
(*    a finite set xs to submodules, commutes with the action mgs_fun_act,   *)
(*    carries a basis of a submodule wt to a basis of its image, and the     *)
(*    trace of a corresponding endomorphism is sg of the trace               *)
(*    (MGSR_TWIST_TRACE, by MODULE_TRACE_LATTICE).                           *)
(* 3. In GL2 of a field the inverse of s is conjugate to a scalar multiple   *)
(*    of s (MGSR_GL2_INVERSE); so a character of GL2 on which the scalars    *)
(*    act trivially takes the same value at s and at its inverse             *)
(*    (MGSR_GL2_CHARACTER_INVERSE). The image of an irreducible submodule    *)
(*    under ph |-> sg o ph is irreducible. A simple type at a prime q        *)
(*    (mgs_simple_type) is stable under complex conjugation and its          *)
(*    character is real (MGSR_SIMPLE_TYPE_REAL, by the orthogonality of      *)
(*    characters).                                                           *)
(* 4. Operators with an invariant kernel on the functions on the pairs of    *)
(*    distinct lines modulo q are equivariant; on a simple type they act as  *)
(*    scalars; hence a function in a simple type of the form                 *)
(*    u(first line) + v(second line) is zero (MGSR_LINE_FUNCTIONS_ZERO).     *)
(*                                                                           *)
(* The needs lines read the files in the order of a fresh load, each under   *)
(* the numeral priorities it has there; type_invention_error is off for the  *)
(* needs lines and on for the text of this file, which is read under         *)
(* prioritize_num with every numeral typed; the interface and the flag are   *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_s_ratlib_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_typea.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
type_invention_error := false;;
needs "FLT/gl2_torus_rational.ml";;
type_invention_error := mg_s_ratlib_saved_tie;;

let mg_s_ratlib_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. Ring endomorphisms of the complex numbers, and class sums of           *)
(* characters of lists.                                                      *)
(* ========================================================================= *)

let MGSR_HOM = prove
 (`!sg. ring_homomorphism (complex_ring,complex_ring) sg
         ==> sg(Cx(&0)) = Cx(&0) /\ sg(Cx(&1)) = Cx(&1) /\
             (!x. sg(--x) = --(sg x)) /\
             (!x y. sg(x + y) = sg x + sg y) /\
             (!x y. sg(x * y) = sg x * sg y) /\
             (!x y. sg(x - y) = sg x - sg y) /\
             (!n. sg(Cx(&n)) = Cx(&n))`,
  GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV;
              IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[complex_sub] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD]);;

let MGSR_HOM_VSUM = prove
 (`!sg (s:J->bool) f.
        ring_homomorphism (complex_ring,complex_ring) sg /\ FINITE s
        ==> sg(vsum s f) = vsum s (\i. sg(f i))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* A family v i of functions indexed by a finite set, each with a system of  *)
(* values ev i p (p in P), and a set W of functions closed under linear      *)
(* combinations: if for every list l of elements of P the combination of the *)
(* v i with the coefficients PRODUCT of the ev i p over l lies in W, then so *)
(* does, for every i0, the sum of the v i over the i with the system of i0.  *)
(* (For W = {0} this is Dedekind's independence of characters.)              *)
let MGSR_CLASS_SUM = prove
 (`!(W:(A->complex)->bool) (P:num->bool).
        (!f gf c1 c2. f IN W /\ gf IN W ==> (\z. c1 * f z + c2 * gf z) IN W)
        ==> !n (s:J->bool) (ev:J->num->complex) (v:J->A->complex).
                s HAS_SIZE n /\
                (!l. ALL (\p. p IN P) l
                     ==> (\z. vsum s
                               (\i. ITLIST (\p t. ev i p * t) l (Cx(&1)) *
                                    v i z)) IN W)
                ==> !i0. i0 IN s
                         ==> (\z. vsum s
                                   (\i. if !p. p IN P ==> ev i p = ev i0 p
                                        then v i z else Cx(&0))) IN W`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "lin") THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[HAS_SIZE_0] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "del")) (LABEL_TAC "hyp")) THEN
  X_GEN_TAC `i0:J` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(s:J->bool)` ASSUME_TAC THENL
   [USE_THEN "del" (MP_TAC o SPEC `i0:J`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE; FINITE_DELETE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i:J. i IN s ==> !p. p IN P ==> (ev:J->num->complex) i p = ev i0 p`
  THENL
   [SUBGOAL_THEN
     `(\z:A. vsum s
              (\i:J. if !p. p IN P ==> (ev:J->num->complex) i p = ev i0 p
                     then (v:J->A->complex) i z else Cx(&0))) =
      (\z. vsum s (\i. ITLIST (\p t. ev i p * t) [] (Cx(&1)) * v i z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITLIST; COMPLEX_MUL_LID] THEN GEN_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      USE_THEN "hyp" MATCH_MP_TAC THEN REWRITE_TAC[ALL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `i1:J` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p1:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(i1:J = i0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((ev:J->num->complex) i0 p1 = ev i0 p1)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(s:J->bool) DELETE i1`; `ev:J->num->complex`;
    `\(i:J) (z:A). ((ev:J->num->complex) i p1 - ev i1 p1) *
                   (v:J->A->complex) i z`]) THEN
  USE_THEN "del" (fun th -> REWRITE_TAC[MATCH_MP th
   (ASSUME `(i1:J) IN s`)]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\z:A. vsum (s DELETE i1)
              (\i:J. ITLIST (\p t. (ev:J->num->complex) i p * t) l (Cx(&1)) *
                     (ev i p1 - ev i1 p1) * (v:J->A->complex) i z)) =
      (\z. Cx(&1) *
           (\z. vsum s
                 (\i. ITLIST (\p t. ev i p * t) (CONS p1 l) (Cx(&1)) *
                      v i z)) z +
           --(ev i1 p1) *
           (\z. vsum s
                 (\i. ITLIST (\p t. ev i p * t) l (Cx(&1)) * v i z)) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITLIST] THEN X_GEN_TAC `z:A` THEN
      TRANS_TAC EQ_TRANS
       `vsum s
         (\i:J. Cx(&1) *
                ((ev:J->num->complex) i p1 *
                 ITLIST (\p t. ev i p * t) l (Cx(&1))) *
                (v:J->A->complex) i z +
                --(ev i1 p1) *
                ITLIST (\p t. ev i p * t) l (Cx(&1)) * v i z)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[VSUM_DELETE] THEN
        REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    COMPLEX_SUB_RZERO] THEN
        MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL]];
      USE_THEN "lin" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "hyp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i0:J`) THEN ASM_REWRITE_TAC[IN_DELETE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z:A. vsum s
            (\i:J. if !p. p IN P ==> (ev:J->num->complex) i p = ev i0 p
                   then (v:J->A->complex) i z else Cx(&0))) =
    (\z. inv(ev i0 p1 - ev i1 p1) *
         (\z. vsum (s DELETE i1)
               (\i. if !p. p IN P ==> ev i p = ev i0 p
                    then (ev i p1 - ev i1 p1) * v i z else Cx(&0))) z +
         Cx(&0) *
         (\z. vsum (s DELETE i1)
               (\i. if !p. p IN P ==> ev i p = ev i0 p
                    then (ev i p1 - ev i1 p1) * v i z else Cx(&0))) z)`
  SUBST1_TAC THENL
   [ALL_TAC; USE_THEN "lin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:A` THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN
   `vsum (s DELETE i1)
     (\i:J. if !p. p IN P ==> (ev:J->num->complex) i p = ev i0 p
            then (ev i p1 - ev i1 p1) * (v:J->A->complex) i z
            else Cx(&0)) =
    (ev i0 p1 - ev i1 p1) *
    vsum s (\i. if !p. p IN P ==> ev i p = ev i0 p
                then v i z else Cx(&0))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_DELETE; GSYM VSUM_COMPLEX_LMUL] THEN
    COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    UNDISCH_TAC `~((ev:J->num->complex) i1 p1 = ev i0 p1)` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* 2. Automorphisms of the complex numbers applied to the values of the      *)
(* functions on a set: the image of a submodule is a submodule (a semilinear *)
(* bijection), the action of a group by permutations of the set commutes     *)
(* with it, and the trace of an endomorphism is carried to its image.        *)
(* ========================================================================= *)

let MGSR_ISO_FACTS = prove
 (`!sg sg'.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg')
        ==> ring_homomorphism (complex_ring,complex_ring) sg /\
            ring_homomorphism (complex_ring,complex_ring) sg' /\
            (!x. sg'(sg x) = x) /\ (!x. sg(sg' x) = x) /\
            sg(Cx(&0)) = Cx(&0) /\ sg(Cx(&1)) = Cx(&1) /\
            (!x. sg(--x) = --(sg x)) /\
            (!x y. sg(x + y) = sg x + sg y) /\
            (!x y. sg(x * y) = sg x * sg y) /\
            sg'(Cx(&0)) = Cx(&0) /\ sg'(Cx(&1)) = Cx(&1) /\
            (!x. sg'(--x) = --(sg' x)) /\
            (!x y. sg'(x + y) = sg' x + sg' y) /\
            (!x y. sg'(x * y) = sg' x * sg' y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_isomorphisms; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `sg:complex->complex` MGSR_HOM) THEN
  MP_TAC(SPEC `sg':complex->complex` MGSR_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MGSR_TWIST_SUBMODULE = prove
 (`!sg sg' (xs:P->bool) wt.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt
        ==> submodule complex_ring
              (product_module xs (\x:P. ring_module complex_ring))
              (IMAGE (\ph. RESTRICTION xs (\x. sg(ph x))) wt)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) MP_TAC) THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET; FORALL_IN_IMAGE;
              FORALL_IN_IMAGE_2; MGSA_IN_CARRIER; COMPLEX_RING_CLAUSES;
              IN_UNIV] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `group_id(FST(product_module xs (\x:P. ring_module complex_ring)))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `ph:P->complex` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `group_inv(FST(product_module xs (\x:P. ring_module complex_ring)))
                (ph:P->complex)` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`ph1:P->complex`; `ph2:P->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `group_mul(FST(product_module xs (\x:P. ring_module complex_ring)))
                (ph1:P->complex) ph2` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:complex`; `ph:P->complex`] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `SND(product_module xs (\x:P. ring_module complex_ring))
         ((sg':complex->complex) c) (ph:P->complex)` THEN
    ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]);;

let MGSR_TWIST_ACT = prove
 (`!(sg:complex->complex) m (xs:P->bool) a s ph.
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        s IN group_carrier(general_linear_group (integer_mod_ring m))
        ==> mgs_fun_act m a xs s (RESTRICTION xs (\x. sg(ph x))) =
            RESTRICTION xs (\x. sg(mgs_fun_act m a xs s ph x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  REWRITE_TAC[MGSA_IN_CARRIER] THEN CONJ_TAC THENL
   [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:int^2^2->P->P)
      (group_inv (general_linear_group (integer_mod_ring m)) s) x IN xs`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ASM_SIMP_TAC[MGSA_FUN_ACT; RESTRICTION]]);;

let MGSR_TWIST_GROUP_SUBMODULE = prove
 (`!sg sg' m (xs:P->bool) a wt.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt
        ==> group_submodule complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs)
              (IMAGE (\ph. RESTRICTION xs (\x. sg(ph x))) wt)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_submodule] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MGSR_TWIST_SUBMODULE THEN
    EXISTS_TAC `sg':complex->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  X_GEN_TAC `ph:P->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MGSR_TWIST_ACT] THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `mgs_fun_act m (a:int^2^2->P->P) xs s (ph:P->complex)` THEN
  ASM_SIMP_TAC[]);;

let MGSR_FUN_MODULE = prove
 (`!(xs:P->bool).
        module complex_ring
          (product_module xs (\x:P. ring_module complex_ring))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
  REWRITE_TAC[MODULE_RING_MODULE]);;

let MGSR_SUB_MODULE = prove
 (`!(xs:P->bool) wt.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt
        ==> module complex_ring
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN
  ASM_REWRITE_TAC[PAIR; MGSR_FUN_MODULE]);;

(* The complex numbers as a module over themselves through an automorphism   *)
(* have the basis {1}.                                                       *)
let MGSR_UNIT_BASIS = prove
 (`!sg sg'.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg')
        ==> module_basis complex_ring
              (algebra_module (complex_ring,complex_ring) sg') {Cx(&1)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  SUBGOAL_THEN
   `module complex_ring (algebra_module (complex_ring,complex_ring) sg')`
  MP_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[algebra_module; module_basis; COMPLEX_RING_CLAUSES] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[module_independent; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`t:complex->bool`; `c:complex->complex`] THEN
    REWRITE_TAC[SET_RULE
     `t SUBSET {a:complex} <=> t = {} \/ t = {a}`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_CASES_TAC `t:complex->bool = {}` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
                         SUBST1_TAC(CONJUNCT1 th)) THEN
    REWRITE_TAC[GROUP_SUM_SING; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                IN_UNIV; IN_SING; FORALL_UNWIND_THM2; COMPLEX_MUL_RID] THEN
    DISCH_THEN(MP_TAC o AP_TERM `sg:complex->complex`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MODULE_SPAN_SING; RING_ADDITIVE_GROUP;
                 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; COMPLEX_MUL_RID] THEN
    X_GEN_TAC `z:complex` THEN EXISTS_TAC `(sg:complex->complex) z` THEN
    ASM_REWRITE_TAC[]]);;

let MGSR_SING_ACTION_SET = prove
 (`!(f:C->B->B) c b.
        (!y. y IN b ==> f c y = y)
        ==> {f x y | x IN {c} /\ y IN b} = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  ASM_MESON_TAC[]);;

(* The semilinear map ph |-> sg o ph from a submodule wt onto a submodule    *)
(* wt': it is linear into wt' with the scalars restricted along sg,          *)
(* injective, and carries a basis of wt to a basis of wt'.                   *)
let MGSR_TWIST_BASIS = prove
 (`!sg sg' (xs:P->bool) wt wt' bl.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt' /\
        (!ph. ph IN wt ==> RESTRICTION xs (\x. sg(ph x)) IN wt') /\
        (!ph. ph IN wt' ==> RESTRICTION xs (\x. sg'(ph x)) IN wt) /\
        FINITE bl /\
        module_basis complex_ring
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring))) bl
        ==> module_homomorphism complex_ring
              ((subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring))),
               restrict_scalars sg
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring)))
                  wt',
                 SND(product_module xs (\x:P. ring_module complex_ring))))
              (\ph. RESTRICTION xs (\x. sg(ph x))) /\
            (!y z. y IN wt /\ z IN wt /\
                   RESTRICTION xs (\x. sg(y x)) =
                   RESTRICTION xs (\x. sg(z x))
                   ==> y = z) /\
            module_basis complex_ring
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
               SND(product_module xs (\x:P. ring_module complex_ring)))
              (IMAGE (\ph. RESTRICTION xs (\x. sg(ph x))) bl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(MATCH_MP MGSR_ISO_FACTS th))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fw") (CONJUNCTS_THEN2 (LABEL_TAC "bw")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `wt subgroup_of FST(product_module xs (\x:P. ring_module complex_ring)) /\
    wt' subgroup_of FST(product_module xs (\x:P. ring_module complex_ring))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!ph. ph IN wt
          ==> ph IN group_carrier
                 (FST(product_module xs (\x:P. ring_module complex_ring)))) /\
    (!ph. ph IN wt'
          ==> ph IN group_carrier
                 (FST(product_module xs (\x:P. ring_module complex_ring))))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt) = wt /\
    group_carrier
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt') = wt'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!psi. psi IN group_carrier
                  (FST(product_module xs (\x:P. ring_module complex_ring)))
          ==> RESTRICTION xs
               (\x. (sg:complex->complex)
                    (RESTRICTION xs (\x. (sg':complex->complex)(psi x)) x)) =
              psi`
  (LABEL_TAC "inv") THENL
   [REWRITE_TAC[PERMUTATION_MODULE_CARRIER; RESTRICTION_UNIQUE] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism complex_ring
     ((subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring))),
      restrict_scalars sg
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
        SND(product_module xs (\x:P. ring_module complex_ring))))
     (\ph. RESTRICTION xs (\x. sg(ph x)))`
  (LABEL_TAC "hom") THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; FST; SND;
                GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
                    COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN wt /\ z IN wt /\
          RESTRICTION xs (\x:P. (sg:complex->complex)(y x)) =
          RESTRICTION xs (\x. sg(z x))
          ==> y = z`
  (LABEL_TAC "inj") THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `sg':complex->complex`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism complex_ring
     ((subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring))),
      restrict_scalars sg
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
        SND(product_module xs (\x:P. ring_module complex_ring))))
     (\ph. RESTRICTION xs (\x. sg(ph x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RESTRICT_SCALARS; FST; GROUP_ISOMORPHISM] THEN
    CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS]) THEN
      SIMP_TAC[FST];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN
        X_GEN_TAC `psi:P->complex` THEN DISCH_TAC THEN
        EXISTS_TAC
         `RESTRICTION xs (\x:P. (sg':complex->complex)(psi x))` THEN
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module complex_ring
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring))) /\
    module complex_ring
     (restrict_scalars (sg:complex->complex)
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
        SND(product_module xs (\x:P. ring_module complex_ring))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MGSR_SUB_MODULE] THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `complex_ring` THEN ASM_SIMP_TAC[MGSR_SUB_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `restrict_scalars (sg:complex->complex)
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
       SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `\ph:P->complex. RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))`;
    `bl:(P->complex)->bool`] MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `sg':complex->complex`;
    `restrict_scalars (sg:complex->complex)
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
       SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `{Cx(&1)}`;
    `IMAGE (\ph:P->complex.
              RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))) bl`]
   MODULE_BASIS_RESTRICT_SCALARS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_SING] THEN
    MATCH_MP_TAC MGSR_UNIT_BASIS THEN
    EXISTS_TAC `sg:complex->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[RESTRICT_SCALARS_COMPOSE] THEN
  SUBGOAL_THEN `(sg:complex->complex) o (sg':complex->complex) = I`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICT_SCALARS_ID] THEN
  MP_TAC(ISPECL
   [`SND(restrict_scalars (sg:complex->complex)
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
           SND(product_module xs (\x:P. ring_module complex_ring))))`;
    `Cx(&1)`;
    `IMAGE (\ph:P->complex.
              RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))) bl`]
   MGSR_SING_ACTION_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE; RESTRICT_SCALARS; SND;
                    PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                    RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_MUL_LID];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* The trace of an endomorphism gf' of wt' that corresponds to gf on wt      *)
(* under ph |-> sg o ph is sg of the trace of gf.                            *)
let MGSR_TWIST_TRACE = prove
 (`!sg sg' (xs:P->bool) wt wt' gf gf'.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        FINITE xs /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt' /\
        (!ph. ph IN wt ==> RESTRICTION xs (\x. sg(ph x)) IN wt') /\
        (!ph. ph IN wt' ==> RESTRICTION xs (\x. sg'(ph x)) IN wt) /\
        module_homomorphism complex_ring
          ((subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
            SND(product_module xs (\x:P. ring_module complex_ring))),
           (subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
            SND(product_module xs (\x:P. ring_module complex_ring)))) gf /\
        module_homomorphism complex_ring
          ((subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
            SND(product_module xs (\x:P. ring_module complex_ring))),
           (subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
            SND(product_module xs (\x:P. ring_module complex_ring)))) gf' /\
        (!ph. ph IN wt
              ==> gf'(RESTRICTION xs (\x. sg(ph x))) =
                  RESTRICTION xs (\x. sg(gf ph x)))
        ==> module_trace complex_ring
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) wt',
               SND(product_module xs (\x:P. ring_module complex_ring))) gf' =
            sg(module_trace complex_ring
                 (subgroup_generated
                   (FST(product_module xs (\x:P. ring_module complex_ring)))
                   wt,
                  SND(product_module xs (\x:P. ring_module complex_ring)))
                 gf)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(MATCH_MP MGSR_ISO_FACTS th))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fw")
       (CONJUNCTS_THEN2 (LABEL_TAC "bw") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm"))))))))) THEN
  MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    FINITELY_GENERATED_PERMUTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `wt:(P->complex)->bool`] SUBMODULE_FINITE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `bl:(P->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_basis complex_ring
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring))) bl`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `FST(product_module xs (\x:P. ring_module complex_ring))`;
      `SND(product_module xs (\x:P. ring_module complex_ring))`;
      `wt:(P->complex)->bool`; `bl:(P->complex)->bool`]
     MODULE_BASIS_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `sg':complex->complex`; `xs:P->bool`;
    `wt:(P->complex)->bool`; `wt':(P->complex)->bool`;
    `bl:(P->complex)->bool`] MGSR_TWIST_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!y z. y IN bl /\ z IN bl /\
          RESTRICTION xs (\x:P. (sg:complex->complex)(y x)) =
          RESTRICTION xs (\x. sg(z x))
          ==> y = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt) = wt`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_TRACE_LATTICE THEN
  MAP_EVERY EXISTS_TAC
   [`\ph:P->complex. RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))`;
    `bl:(P->complex)->bool`] THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC MGSR_SUB_MODULE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. GL2 of a field: the inverse of a matrix s is conjugate to a scalar     *)
(* multiple of s, so a character of a module on which the scalar matrices    *)
(* act trivially has the same value at s and at its inverse; the character   *)
(* of a simple type is real, and a simple type is stable under complex       *)
(* conjugation of the values.                                                *)
(* ========================================================================= *)

let MGSR_MAT_K1 = prove
 (`!(f:A ring) a b c d z.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ z IN ring_carrier f /\
        ring_mul f z (ring_sub f (ring_mul f a d) (ring_mul f b c)) =
        ring_1 f
        ==> ring_matrix_mul f
              (ring_matrix_mul f (ring_mat2 a b c d)
                (ring_matrix_mul f
                  (ring_mat2 b (ring_0 f) (ring_sub f d a) (ring_neg f b))
                  (ring_mat2 z (ring_0 f) (ring_0 f) z)))
              (ring_mat2 a b c d) =
            ring_mat2 b (ring_0 f) (ring_sub f d a) (ring_neg f b)`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

let MGSR_MAT_K2 = prove
 (`!(f:A ring) a b c d z.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ z IN ring_carrier f /\
        ring_mul f z (ring_sub f (ring_mul f a d) (ring_mul f b c)) =
        ring_1 f
        ==> ring_matrix_mul f
              (ring_matrix_mul f (ring_mat2 a b c d)
                (ring_matrix_mul f
                  (ring_mat2 c (ring_sub f d a) (ring_0 f) (ring_neg f c))
                  (ring_mat2 z (ring_0 f) (ring_0 f) z)))
              (ring_mat2 a b c d) =
            ring_mat2 c (ring_sub f d a) (ring_0 f) (ring_neg f c)`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

let MGSR_MAT_K3 = prove
 (`!(f:A ring) a d z.
        a IN ring_carrier f /\ d IN ring_carrier f /\ z IN ring_carrier f /\
        ring_mul f z
         (ring_sub f (ring_mul f a d) (ring_mul f (ring_0 f) (ring_0 f))) =
        ring_1 f
        ==> ring_matrix_mul f
              (ring_matrix_mul f (ring_mat2 a (ring_0 f) (ring_0 f) d)
                (ring_matrix_mul f
                  (ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_0 f))
                  (ring_mat2 z (ring_0 f) (ring_0 f) z)))
              (ring_mat2 a (ring_0 f) (ring_0 f) d) =
            ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_0 f)`,
  REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC);;

let MGSR_DET_NZ1 = prove
 (`!(f:A ring) a b d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        d IN ring_carrier f /\ ~(b = ring_0 f)
        ==> ~(ring_sub f (ring_mul f b (ring_neg f b))
                         (ring_mul f (ring_0 f) (ring_sub f d a)) =
              ring_0 f)`,
  FIELD_TAC);;

let MGSR_DET_NZ2 = prove
 (`!(f:A ring) a c d.
        field f /\ a IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ~(ring_sub f (ring_mul f c (ring_neg f c))
                         (ring_mul f (ring_sub f d a) (ring_0 f)) =
              ring_0 f)`,
  FIELD_TAC);;

let MGSR_DET_NZ3 = prove
 (`!(f:A ring).
        field f
        ==> ~(ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                         (ring_mul f (ring_1 f) (ring_1 f)) =
              ring_0 f)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN RING_TAC);;

let MGSR_GL2_MEM = prove
 (`!(f:A ring) a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f)
        ==> ring_mat2 a b c d IN group_carrier(general_linear_group f)`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_SUB; RING_MUL]);;

let MGSR_GL2_INVERSE = prove
 (`!(f:A ring) s.
        field f /\ s IN group_carrier(general_linear_group f)
        ==> ?h z. h IN group_carrier(general_linear_group f) /\
                  ring_unit f z /\
                  group_inv (general_linear_group f) s =
                  group_mul (general_linear_group f)
                   (group_inv (general_linear_group f) h)
                   (group_mul (general_linear_group f) s
                     (group_mul (general_linear_group f) h
                       (ring_mat2 z (ring_0 f) (ring_0 f) z)))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN
   `?z:A. z IN ring_carrier f /\ ring_unit f z /\
          ring_mul f z (ring_sub f (ring_mul f a d) (ring_mul f b c)) =
          ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_inv f (ring_sub f (ring_mul f a d) (ring_mul f b c)):A` THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL; RING_UNIT_INV;
                 RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 z (ring_0 f) (ring_0 f) z IN
    group_carrier(general_linear_group (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?h:A^2^2.
        h IN group_carrier(general_linear_group f) /\
        ring_matrix_mul f
         (ring_matrix_mul f (ring_mat2 a b c d)
           (ring_matrix_mul f h (ring_mat2 z (ring_0 f) (ring_0 f) z)))
         (ring_mat2 a b c d) = h`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `b:A = ring_0 f` THENL
     [ASM_CASES_TAC `c:A = ring_0 f` THENL
       [EXISTS_TAC
         `ring_mat2 (ring_0 f) (ring_1 f) (ring_1 f) (ring_0 f):A^2^2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MGSR_GL2_MEM THEN
          ASM_SIMP_TAC[RING_0; RING_1; MGSR_DET_NZ3];
          UNDISCH_TAC
           `ring_mul f z (ring_sub f (ring_mul f a d) (ring_mul f b c)):A =
            ring_1 f` THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          MATCH_MP_TAC MGSR_MAT_K3 THEN ASM_REWRITE_TAC[]];
        EXISTS_TAC
         `ring_mat2 c (ring_sub f d a) (ring_0 f) (ring_neg f c):A^2^2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MGSR_GL2_MEM THEN
          ASM_SIMP_TAC[RING_0; RING_SUB; RING_NEG; MGSR_DET_NZ2];
          MATCH_MP_TAC MGSR_MAT_K2 THEN REPEAT CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC]];
      EXISTS_TAC
       `ring_mat2 b (ring_0 f) (ring_sub f d a) (ring_neg f b):A^2^2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MGSR_GL2_MEM THEN
        ASM_SIMP_TAC[RING_0; RING_SUB; RING_NEG; MGSR_DET_NZ1];
        MATCH_MP_TAC MGSR_MAT_K1 THEN REPEAT CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:A^2^2`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  TRANS_TAC EQ_TRANS
   `group_mul (general_linear_group f)
      (group_inv (general_linear_group f) (h:A^2^2))
      (group_mul (general_linear_group f)
        (group_mul (general_linear_group f) (ring_mat2 a b c d)
          (group_mul (general_linear_group f) h
            (ring_mat2 z (ring_0 f) (ring_0 f) z)))
        (ring_mat2 a b c d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP); GROUP_MUL_LINV]]);;

let MGSR_GL2_CHARACTER_INVERSE = prove
 (`!(k:B ring) (f:A ring) (M:C group#(B->C->C)) act bs s.
        field f /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!z x. ring_unit f z /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 z (ring_0 f) (ring_0 f) z) x = x) /\
        s IN group_carrier(general_linear_group f)
        ==> group_character k (general_linear_group f) M act
              (group_inv (general_linear_group f) s) =
            group_character k (general_linear_group f) M act s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A^2^2`] MGSR_GL2_INVERSE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:A^2^2`; `z:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `ring_mat2 z (ring_0 f) (ring_0 f) z IN
    group_carrier(general_linear_group (f:A ring))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  TRANS_TAC EQ_TRANS
   `group_character k (general_linear_group f) (M:C group#(B->C->C)) act
     (group_mul (general_linear_group f)
       (group_inv (general_linear_group f) (h:A^2^2))
       (group_mul (general_linear_group f) s
         (group_inv (general_linear_group f)
           (group_inv (general_linear_group f) h))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_character] THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL; GROUP_INV];
    MATCH_MP_TAC GROUP_CHARACTER_CONJ THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_SIMP_TAC[GROUP_INV]]);;

(* Irreducibility of a submodule in terms of the submodules of the ambient   *)
(* module that it contains.                                                  *)
let MGSR_IRREDUCIBLE_ALT = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) wt.
        group_module r G M act /\ group_submodule r G M act wt
        ==> (irreducible_group_module r G
               (subgroup_generated (FST M) wt,SND M) act <=>
             ~(wt = {group_id(FST M)}) /\
             !s. group_submodule r G M act s /\ s SUBSET wt
                 ==> s = {group_id(FST M)} \/ s = wt)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `W:B group`; `e:A->B->B`; `act:K->B->B`;
    `wt:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `(W:B group,e:A->B->B)`; `act:K->B->B`;
    `wt:B->bool`] GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `W:B group`; `e:A->B->B`; `act:K->B->B`;
    `wt:B->bool`] GROUP_SUBMODULE_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated W wt) = (wt:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[FST];
    ASM_REWRITE_TAC[irreducible_group_module; trivial_group; FST; SND;
                    CONJUNCT2 SUBGROUP_GENERATED]]);;

let MGSR_FUN_GROUP_MODULE = prove
 (`!m (xs:P->bool) a.
        group_action (general_linear_group (integer_mod_ring m)) xs a
        ==> group_module complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
  EXISTS_TAC `a:int^2^2->P->P` THEN
  ASM_REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV]);;

let MGSR_TWIST_INV = prove
 (`!sg sg' (xs:P->bool) psi.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        psi IN group_carrier
                (FST(product_module xs (\x:P. ring_module complex_ring)))
        ==> RESTRICTION xs
             (\x. sg(RESTRICTION xs (\x. sg'(psi x)) x)) = psi /\
            RESTRICTION xs
             (\x. sg'(RESTRICTION xs (\x. sg(psi x)) x)) = psi`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) MP_TAC) THEN
  REWRITE_TAC[PERMUTATION_MODULE_CARRIER; RESTRICTION_UNIQUE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]);;

let MGSR_TWIST_INJ = prove
 (`!sg sg' (xs:P->bool) y z.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        y IN group_carrier
              (FST(product_module xs (\x:P. ring_module complex_ring))) /\
        z IN group_carrier
              (FST(product_module xs (\x:P. ring_module complex_ring))) /\
        RESTRICTION xs (\x. sg(y x)) = RESTRICTION xs (\x. sg(z x))
        ==> y = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:P` o
    GEN_REWRITE_RULE I [RESTRICTION_EXTENSION]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `sg':complex->complex`) THEN
  ASM_REWRITE_TAC[]);;

let MGSR_TWIST_ZERO = prove
 (`!sg (xs:P->bool).
        ring_homomorphism (complex_ring,complex_ring) sg
        ==> RESTRICTION xs
             (\x. sg(group_id
                       (FST(product_module xs
                             (\x:P. ring_module complex_ring))) x)) =
            group_id(FST(product_module xs (\x:P. ring_module complex_ring)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]);;

let MGSR_GSUB_FACTS = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) s.
        group_submodule r G M act s
        ==> (!y. y IN s ==> y IN group_carrier(FST M)) /\
            group_id(FST M) IN s`,
  REWRITE_TAC[group_submodule; SUBMODULE_GEN; subgroup_of; SUBSET] THEN
  SIMP_TAC[]);;

(* The image of an irreducible submodule is irreducible.                     *)
let MGSR_TWIST_IRREDUCIBLE = prove
 (`!sg sg' m (xs:P->bool) a wt.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        irreducible_group_module complex_ring
          (general_linear_group (integer_mod_ring m))
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs)
        ==> irreducible_group_module complex_ring
              (general_linear_group (integer_mod_ring m))
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring)))
                (IMAGE (\ph. RESTRICTION xs (\x. sg(ph x))) wt),
               SND(product_module xs (\x:P. ring_module complex_ring)))
              (mgs_fun_act m a xs)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") MP_TAC))) THEN
  USE_THEN "iso" (STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`]
    MGSR_FUN_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_isomorphisms (complex_ring,complex_ring) (sg',sg)`
  (LABEL_TAC "iso'") THENL
   [USE_THEN "iso" MP_TAC THEN
    REWRITE_TAC[ring_isomorphisms; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule complex_ring
      (general_linear_group (integer_mod_ring m))
      (product_module xs (\x:P. ring_module complex_ring))
      (mgs_fun_act m a xs)
      (IMAGE (\ph. RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))) wt)`
  (LABEL_TAC "sub'") THENL
   [MATCH_MP_TAC MGSR_TWIST_GROUP_SUBMODULE THEN
    EXISTS_TAC `sg':complex->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o MATCH_MP MGSR_GSUB_FACTS) THEN
  ASM_SIMP_TAC[MGSR_IRREDUCIBLE_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "irr")) THEN
  CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "triv") THEN USE_THEN "nz" MP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN REWRITE_TAC[SUBSET; IN_SING] THEN
    X_GEN_TAC `ph:P->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSR_TWIST_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`sg:complex->complex`; `sg':complex->complex`; `xs:P->bool`] THEN
    ASM_SIMP_TAC[GROUP_ID; MGSR_TWIST_ZERO] THEN
    SUBGOAL_THEN
     `RESTRICTION xs (\x:P. (sg:complex->complex)(ph x)) IN
      IMAGE (\ph. RESTRICTION xs (\x. sg(ph x))) wt`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ph:P->complex` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  X_GEN_TAC `s:(P->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gs") (LABEL_TAC "ss")) THEN
  USE_THEN "gs" (STRIP_ASSUME_TAC o MATCH_MP MGSR_GSUB_FACTS) THEN
  USE_THEN "irr" (MP_TAC o SPEC
   `IMAGE (\ph:P->complex.
             RESTRICTION xs (\x:P. (sg':complex->complex)(ph x))) s`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MGSR_TWIST_GROUP_SUBMODULE THEN
      EXISTS_TAC `sg:complex->complex` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:P->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:P->complex) IN
        IMAGE (\ph. RESTRICTION xs (\x:P. (sg:complex->complex)(ph x))) wt`
      MP_TAC THENL
       [USE_THEN "ss" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `ph:P->complex`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[MGSR_TWIST_INV]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN REWRITE_TAC[SUBSET; IN_SING] THEN
    X_GEN_TAC `y:P->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSR_TWIST_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`sg':complex->complex`; `sg:complex->complex`; `xs:P->bool`] THEN
    ASM_SIMP_TAC[GROUP_ID; MGSR_TWIST_ZERO] THEN
    SUBGOAL_THEN
     `RESTRICTION xs (\x:P. (sg':complex->complex)(y x)) IN
      IMAGE (\ph. RESTRICTION xs (\x. sg'(ph x))) s`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:P->complex` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]];
    DISJ2_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `ph:P->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ph:P->complex) IN
      IMAGE (\ph. RESTRICTION xs (\x:P. (sg':complex->complex)(ph x))) s`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:P->complex`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[MGSR_TWIST_INV]]);;

let MGSR_SCALAR_IN_GL = prove
 (`!(f:A ring) z.
        ring_unit f z
        ==> ring_mat2 z (ring_0 f) (ring_0 f) z IN
            group_carrier(general_linear_group f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
               RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL]);;

(* The scalar matrices fix the pairs of lines and act trivially on the       *)
(* functions on them.                                                        *)
let MGSR_PAIRS_SCALAR = prove
 (`!q z x.
        prime q /\ ring_unit (integer_mod_ring q) z /\ x IN ml_line_pairs q
        ==> mgs_pairs_act q
              (ring_mat2 z (ring_0 (integer_mod_ring q))
                           (ring_0 (integer_mod_ring q)) z) x = x`,
  REWRITE_TAC[mgs_pairs_act; ml_line_pairs; IN_ELIM_THM;
              CUSPIDAL_PROJLINE_RING_LINES;
              GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_FIXES_LINES; FIELD_INTEGER_MOD_RING;
               PAIR]);;

let MGSR_FUN_SCALAR = prove
 (`!q z (y:(int^2->bool)#(int^2->bool)->complex).
        prime q /\ ring_unit (integer_mod_ring q) z /\
        y IN group_carrier
              (FST(product_module (ml_line_pairs q)
                    (\pr:(int^2->bool)#(int^2->bool).
                         ring_module complex_ring)))
        ==> mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
              (ring_mat2 z (ring_0 (integer_mod_ring q))
                           (ring_0 (integer_mod_ring q)) z) y = y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ml_line_pairs q`; `complex_ring`] PERMUTATION_MODULE_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MGSA_FUN_ACT] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `ml_line_pairs q`; `mgs_pairs_act q`;
    `ring_mat2 z (ring_0 (integer_mod_ring q))
                 (ring_0 (integer_mod_ring q)) z:int^2^2`;
    `x:(int^2->bool)#(int^2->bool)`] GROUP_ACTION_LINV) THEN
  ASM_SIMP_TAC[MGSP_PAIRS_ACTION; MGSR_SCALAR_IN_GL; MGSR_PAIRS_SCALAR]);;

(* If |s|^-1 SUM c d = 0 over a finite nonempty set and d is the conjugate   *)
(* of c, then c = 0 (the sum is a sum of squares of norms).                  *)
let MGSR_ORTH_POS = prove
 (`!(s:K->bool) c d.
        FINITE s /\ ~(s = {}) /\ (!gf. gf IN s ==> d gf = cnj(c gf)) /\
        ring_mul complex_ring
         (ring_inv complex_ring (ring_of_num complex_ring (CARD s)))
         (ring_sum complex_ring s (\gf. ring_mul complex_ring (c gf) (d gf))) =
        ring_0 complex_ring
        ==> !gf. gf IN s ==> c gf = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM;
               COMPLEX_RING_SUM] THEN
  SUBGOAL_THEN
   `vsum s (\gf:K. c gf * cnj(c gf)) =
    Cx(sum s (\gf. norm(c gf:complex) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VSUM_CX] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `gf:K` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
               CARD_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\gf:K. norm(c gf:complex) pow 2`; `s:K->bool`]
    SUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_POW_EQ_0; COMPLEX_NORM_ZERO;
                  ARITH_EQ]);;

let MGSR_FINITE_BASIS = prove
 (`!(xs:P->bool) wt.
        FINITE xs /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt
        ==> ?bl. FINITE bl /\
                 module_basis complex_ring
                  (subgroup_generated
                    (FST(product_module xs (\x:P. ring_module complex_ring)))
                    wt,
                   SND(product_module xs (\x:P. ring_module complex_ring)))
                  bl`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    FINITELY_GENERATED_PERMUTATION_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `wt:(P->complex)->bool`] SUBMODULE_FINITE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR; FIELD_COMPLEX_RING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bl:(P->complex)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `wt:(P->complex)->bool`; `bl:(P->complex)->bool`]
   MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* The character of a simple type at a prime q is real, and the type is      *)
(* stable under complex conjugation of the values of its functions: the      *)
(* conjugate submodule has the conjugate character, which is the character   *)
(* at the inverse, that is the character itself; so the two are isomorphic   *)
(* by the orthogonality of characters, and equal because a simple type       *)
(* occurs once.                                                              *)
let MGSR_SIMPLE_TYPE_REAL = prove
 (`!q wt.
        prime q /\ mgs_simple_type q wt
        ==> (!ph. ph IN wt
                  ==> RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)) IN wt) /\
            (!s. s IN group_carrier
                       (general_linear_group (integer_mod_ring q))
                 ==> cnj(group_character complex_ring
                          (general_linear_group (integer_mod_ring q))
                          (subgroup_generated
                            (FST(product_module (ml_line_pairs q)
                                  (\pr:(int^2->bool)#(int^2->bool).
                                       ring_module complex_ring))) wt,
                           SND(product_module (ml_line_pairs q)
                                 (\pr:(int^2->bool)#(int^2->bool).
                                      ring_module complex_ring)))
                          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
                          s) =
                     group_character complex_ring
                      (general_linear_group (integer_mod_ring q))
                      (subgroup_generated
                        (FST(product_module (ml_line_pairs q)
                              (\pr:(int^2->bool)#(int^2->bool).
                                   ring_module complex_ring))) wt,
                       SND(product_module (ml_line_pairs q)
                             (\pr:(int^2->bool)#(int^2->bool).
                                  ring_module complex_ring)))
                      (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
                      s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[mgs_simple_type] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "irr") (CONJUNCTS_THEN2 (LABEL_TAC "once") (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASSUME_TAC(SPEC `q:num` MGSP_PAIRS_ACTION) THEN
  SUBGOAL_THEN `FINITE(ml_line_pairs q)` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
    ASM_REWRITE_TAC[mgs_torus_set] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_isomorphisms (complex_ring,complex_ring) (cnj,cnj)`
  (LABEL_TAC "iso") THENL
   [REWRITE_TAC[ring_isomorphisms; RING_HOMOMORPHISM_CNJ; CNJ_CNJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`]
    MGSR_FUN_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gm") THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o MATCH_MP MGSR_GSUB_FACTS) THEN
  USE_THEN "sub" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[group_submodule]) THEN
  MP_TAC(ISPECL
   [`cnj`; `cnj`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_TWIST_GROUP_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sub'") THEN
  USE_THEN "sub'" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[group_submodule]) THEN
  MP_TAC(ISPECL
   [`cnj`; `cnj`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_TWIST_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "irr'") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `product_module (ml_line_pairs q)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
     int^2^2->((int^2->bool)#(int^2->bool)->complex)->
     ((int^2->bool)#(int^2->bool)->complex)`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gmw") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `product_module (ml_line_pairs q)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
     int^2^2->((int^2->bool)#(int^2->bool)->complex)->
     ((int^2->bool)#(int^2->bool)->complex)`;
    `IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
           (wt:((int^2->bool)#(int^2->bool)->complex)->bool)`]
   GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gmw'") THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
       wt) = wt /\
    group_carrier
     (subgroup_generated
       (FST(product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
       (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) wt)) =
    IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) wt`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBMODULE_GEN]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!ph. ph IN wt
          ==> RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)) IN
              IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                    wt) /\
    (!ph. ph IN IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                      wt
          ==> RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)) IN wt)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `ph:(int^2->bool)#(int^2->bool)->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ph:(int^2->bool)#(int^2->bool)->complex` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `ph:(int^2->bool)#(int^2->bool)->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`cnj`; `cnj`; `ml_line_pairs q`;
        `ph:(int^2->bool)#(int^2->bool)->complex`] MGSR_TWIST_INV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ml_line_pairs q`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `bl:((int^2->bool)#(int^2->bool)->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`cnj`; `cnj`; `ml_line_pairs q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
           (wt:((int^2->bool)#(int^2->bool)->complex)->bool)`;
    `bl:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_TWIST_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> group_character complex_ring
             (general_linear_group (integer_mod_ring q))
             (subgroup_generated
               (FST(product_module (ml_line_pairs q)
                     (\pr:(int^2->bool)#(int^2->bool).
                          ring_module complex_ring)))
               (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                      wt),
              SND(product_module (ml_line_pairs q)
                    (\pr:(int^2->bool)#(int^2->bool).
                         ring_module complex_ring)))
             (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s =
            cnj(group_character complex_ring
                 (general_linear_group (integer_mod_ring q))
                 (subgroup_generated
                   (FST(product_module (ml_line_pairs q)
                         (\pr:(int^2->bool)#(int^2->bool).
                              ring_module complex_ring))) wt,
                  SND(product_module (ml_line_pairs q)
                        (\pr:(int^2->bool)#(int^2->bool).
                             ring_module complex_ring)))
                 (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s)`
  (LABEL_TAC "chi'") THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[group_character] THEN
    SUBGOAL_THEN
     `!ph:(int^2->bool)#(int^2->bool)->complex.
        ph IN wt
        ==> mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q) s
             (RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) =
            RESTRICTION (ml_line_pairs q)
             (\x. cnj(mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q) s
                       ph x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MGSR_TWIST_ACT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "gmw" (MP_TAC o SPEC `s:int^2^2` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [group_module]) THEN
    USE_THEN "gmw'" (MP_TAC o SPEC `s:int^2^2` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [group_module]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC MGSR_TWIST_TRACE THEN EXISTS_TAC `cnj` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> group_character complex_ring
             (general_linear_group (integer_mod_ring q))
             (subgroup_generated
               (FST(product_module (ml_line_pairs q)
                     (\pr:(int^2->bool)#(int^2->bool).
                          ring_module complex_ring))) wt,
              SND(product_module (ml_line_pairs q)
                    (\pr:(int^2->bool)#(int^2->bool).
                         ring_module complex_ring)))
             (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
             (group_inv (general_linear_group (integer_mod_ring q)) s) =
            group_character complex_ring
             (general_linear_group (integer_mod_ring q))
             (subgroup_generated
               (FST(product_module (ml_line_pairs q)
                     (\pr:(int^2->bool)#(int^2->bool).
                          ring_module complex_ring))) wt,
              SND(product_module (ml_line_pairs q)
                    (\pr:(int^2->bool)#(int^2->bool).
                         ring_module complex_ring)))
             (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s`
  (LABEL_TAC "chinv") THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSR_GL2_CHARACTER_INVERSE THEN
    EXISTS_TAC `bl:((int^2->bool)#(int^2->bool)->complex)->bool` THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FST] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MGSR_FUN_SCALAR THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
            (general_linear_group (integer_mod_ring q):(int^2^2)group))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module complex_ring
     (subgroup_generated
       (FST(product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
       wt,
      SND(product_module (ml_line_pairs q)
            (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))) /\
    finitely_generated_module complex_ring
     (subgroup_generated
       (FST(product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
       (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) wt),
      SND(product_module (ml_line_pairs q)
            (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THENL
     [EXISTS_TAC `bl:((int^2->bool)#(int^2->bool)->complex)->bool`;
      EXISTS_TAC
       `IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
              (bl:((int^2->bool)#(int^2->bool)->complex)->bool)`] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?f. group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring q))
          ((subgroup_generated
             (FST(product_module (ml_line_pairs q)
                   (\pr:(int^2->bool)#(int^2->bool).
                        ring_module complex_ring))) wt,
            SND(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))),
           (subgroup_generated
             (FST(product_module (ml_line_pairs q)
                   (\pr:(int^2->bool)#(int^2->bool).
                        ring_module complex_ring)))
             (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                    wt),
            SND(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q),
           mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) f /\
        module_isomorphism complex_ring
          ((subgroup_generated
             (FST(product_module (ml_line_pairs q)
                   (\pr:(int^2->bool)#(int^2->bool).
                        ring_module complex_ring))) wt,
            SND(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))),
           (subgroup_generated
             (FST(product_module (ml_line_pairs q)
                   (\pr:(int^2->bool)#(int^2->bool).
                        ring_module complex_ring)))
             (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                    wt),
            SND(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring)))) f`
  (X_CHOOSE_THEN
    `f:((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`
    (CONJUNCTS_THEN2 (LABEL_TAC "fhom") (LABEL_TAC "fiso"))) THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `(subgroup_generated
         (FST(product_module (ml_line_pairs q)
               (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
         wt,
        SND(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`;
      `(subgroup_generated
         (FST(product_module (ml_line_pairs q)
               (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
         (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) wt),
        SND(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`]
     GROUP_CHARACTER_ORTHOGONALITY_NONISOMORPHIC) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`group_carrier
        (general_linear_group (integer_mod_ring q):(int^2^2)group)`;
      `\gf:int^2^2.
         group_character complex_ring
          (general_linear_group (integer_mod_ring q))
          (subgroup_generated
            (FST(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))) wt,
           SND(product_module (ml_line_pairs q)
                 (\pr:(int^2->bool)#(int^2->bool).
                      ring_module complex_ring)))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
          (group_inv (general_linear_group (integer_mod_ring q)) gf)`;
      `\gf:int^2^2.
         group_character complex_ring
          (general_linear_group (integer_mod_ring q))
          (subgroup_generated
            (FST(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring)))
            (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x)))
                   wt),
           SND(product_module (ml_line_pairs q)
                 (\pr:(int^2->bool)#(int^2->bool).
                      ring_module complex_ring)))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) gf`]
     MGSR_ORTH_POS) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC
       `group_id(general_linear_group (integer_mod_ring q)):int^2^2` THEN
      REWRITE_TAC[GROUP_ID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `group_id(general_linear_group (integer_mod_ring q)):int^2^2`) THEN
    REWRITE_TAC[GROUP_ID; GROUP_INV_ID] THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `(subgroup_generated
         (FST(product_module (ml_line_pairs q)
               (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
         wt,
        SND(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`;
      `bl:((int^2->bool)#(int^2->bool)->complex)->bool`]
     GROUP_CHARACTER_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_RING_OF_NUM; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `subgroup_generated
        (FST(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
        (wt:((int^2->bool)#(int^2->bool)->complex)->bool)`;
      `SND(product_module (ml_line_pairs q)
            (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))`;
      `bl:((int^2->bool)#(int^2->bool)->complex)->bool`]
     MODULE_BASIS_EMPTY) THEN
    ASM_SIMP_TAC[MGSR_SUB_MODULE; COMPLEX_RING_CLAUSES; CX_INJ;
                 REAL_OF_NUM_EQ; ARITH_EQ] THEN
    USE_THEN "irr" MP_TAC THEN
    REWRITE_TAC[irreducible_group_module; FST] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ph:(int^2->bool)#(int^2->bool)->complex` THEN DISCH_TAC THEN
    USE_THEN "once" (MP_TAC o SPEC
     `f:((int^2->bool)#(int^2->bool)->complex)->
        ((int^2->bool)#(int^2->bool)->complex)`) THEN
    ANTS_TAC THENL
     [USE_THEN "fhom" MP_TAC THEN
      REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN; FST;
                  SND; GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:complex`) THEN
    USE_THEN "fiso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[FST] THEN
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (ml_line_pairs q)
       (\x. cnj((ph:(int^2->bool)#(int^2->bool)->complex) x))` o
     GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(int^2->bool)#(int^2->bool)->complex`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `(subgroup_generated
         (FST(product_module (ml_line_pairs q)
               (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
         wt,
        SND(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`;
      `(subgroup_generated
         (FST(product_module (ml_line_pairs q)
               (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
         (IMAGE (\ph. RESTRICTION (ml_line_pairs q) (\x. cnj(ph x))) wt),
        SND(product_module (ml_line_pairs q)
              (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->complex)->
       ((int^2->bool)#(int^2->bool)->complex)`;
      `f:((int^2->bool)#(int^2->bool)->complex)->
         ((int^2->bool)#(int^2->bool)->complex)`;
      `bl:((int^2->bool)#(int^2->bool)->complex)->bool`; `s:int^2^2`]
     GROUP_CHARACTER_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 4. Operators with an invariant kernel on the functions on a finite set    *)
(* with a group action; the functions of one line on the pairs of lines; a   *)
(* function u(first line) + v(second line) in a simple type is 0.            *)
(* ========================================================================= *)

let MGSR_KERNEL_HOM = prove
 (`!m (xs:P->bool) a (kf:P->P->complex).
        FINITE xs /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        (!s x y. s IN group_carrier
                       (general_linear_group (integer_mod_ring m)) /\
                 x IN xs /\ y IN xs
                 ==> kf (a s x) (a s y) = kf x y)
        ==> group_module_homomorphism complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring),
               product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs,mgs_fun_act m a xs)
              (\ph. RESTRICTION xs (\x. vsum xs (\y. kf x y * ph y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "inv"))) THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; MGSA_IN_CARRIER;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`ph1:P->complex`; `ph2:P->complex`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:P` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`c:complex`; `ph:P->complex`] THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:P` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `ph:P->complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  REWRITE_TAC[MGSA_IN_CARRIER] THEN CONJ_TAC THENL
   [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `p:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group (integer_mod_ring m)) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN xs
        ==> (a:int^2^2->P->P)
             (group_inv (general_linear_group (integer_mod_ring m)) s) w IN
            xs`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MGSA_FUN_ACT; RESTRICTION] THEN
  MP_TAC(ISPECL
   [`\y:P. (kf:P->P->complex)
            ((a:int^2^2->P->P)
              (group_inv (general_linear_group (integer_mod_ring m)) s) p)
            y * ph y`;
    `(a:int^2^2->P->P)
      (group_inv (general_linear_group (integer_mod_ring m)) s)`;
    `xs:P->bool`] VSUM_BIJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ACTION_BIJECTIVE THEN
    EXISTS_TAC
     `general_linear_group (integer_mod_ring m):(int^2^2)group` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `w:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[MGSA_FUN_ACT]);;

let MGSR_HOM_RESTRICT = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) wt e.
        group_module_homomorphism r G (M,N) (act,act') e
        ==> group_module_homomorphism r G
              ((subgroup_generated (FST M) wt,SND M),N) (act,act') e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]]);;

let MGSR_PAIRS_FST_INJ = prove
 (`!q s x y.
        s IN group_carrier(general_linear_group (integer_mod_ring q)) /\
        x IN ml_line_pairs q /\ y IN ml_line_pairs q
        ==> (FST(mgs_pairs_act q s x) = FST(mgs_pairs_act q s y) <=>
             FST x = FST y) /\
            (SND(mgs_pairs_act q s x) = SND(mgs_pairs_act q s y) <=>
             SND x = SND y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gf z z'.
        (FST z = FST z'
         ==> FST(mgs_pairs_act q gf z) = FST(mgs_pairs_act q gf z')) /\
        (SND z = SND z'
         ==> SND(mgs_pairs_act q gf z) = SND(mgs_pairs_act q gf z'))`
  (LABEL_TAC "triv") THENL
   [REWRITE_TAC[mgs_pairs_act; FST; SND] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
     (group_inv (general_linear_group (integer_mod_ring q)) s)
     (mgs_pairs_act q s x) = x /\
    mgs_pairs_act q
     (group_inv (general_linear_group (integer_mod_ring q)) s)
     (mgs_pairs_act q s y) = y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `ml_line_pairs q` THEN
    ASM_REWRITE_TAC[MGSP_PAIRS_ACTION];
    ALL_TAC] THEN
  USE_THEN "triv" (MP_TAC o SPECL
   [`s:int^2^2`; `x:(int^2->bool)#(int^2->bool)`;
    `y:(int^2->bool)#(int^2->bool)`]) THEN
  REMOVE_THEN "triv" (MP_TAC o SPECL
   [`group_inv (general_linear_group (integer_mod_ring q)) (s:int^2^2)`;
    `mgs_pairs_act q s x`; `mgs_pairs_act q s y`]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* Sums over the pairs with a given first or second line.                    *)
let MGSR_LINE_SUM_FST = prove
 (`!q (u:(int^2->bool)->complex) v l1.
        prime q /\ l1 IN cuspidal_projline q
        ==> vsum (ml_line_pairs q)
              (\z. (if l1 = FST z then Cx(&1) else Cx(&0)) *
                   (u(FST z) + v(SND z))) =
            Cx(&q) * u l1 + (vsum (cuspidal_projline q) v - v l1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (\l:int^2->bool. (l1:int^2->bool,l))
                (cuspidal_projline q DELETE l1))
         (\z. (u:(int^2->bool)->complex)(FST z) + v(SND z))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LID;
                COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE;
                IN_DELETE; ml_line_pairs; PAIR_EQ; FST; SND] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\l:int^2->bool. (l1:int^2->bool,l)`;
    `\z:(int^2->bool)#(int^2->bool).
        (u:(int^2->bool)->complex)(FST z) +
        (v:(int^2->bool)->complex)(SND z)`;
    `cuspidal_projline q DELETE l1`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; FST; SND] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_DELETE] THEN
  ASM_SIMP_TAC[FINITE_DELETE; VSUM_CONST; CARD_DELETE; ADD_SUB;
               COMPLEX_CMUL; VSUM_DELETE; ETA_AX] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let MGSR_LINE_SUM_SND = prove
 (`!q (u:(int^2->bool)->complex) v l2.
        prime q /\ l2 IN cuspidal_projline q
        ==> vsum (ml_line_pairs q)
              (\z. (if l2 = SND z then Cx(&1) else Cx(&0)) *
                   (u(FST z) + v(SND z))) =
            (vsum (cuspidal_projline q) u - u l2) + Cx(&q) * v l2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (\l:int^2->bool. (l,l2:int^2->bool))
                (cuspidal_projline q DELETE l2))
         (\z. (u:(int^2->bool)->complex)(FST z) + v(SND z))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LID;
                COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE;
                IN_DELETE; ml_line_pairs; PAIR_EQ; FST; SND] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\l:int^2->bool. (l,l2:int^2->bool)`;
    `\z:(int^2->bool)#(int^2->bool).
        (u:(int^2->bool)->complex)(FST z) +
        (v:(int^2->bool)->complex)(SND z)`;
    `cuspidal_projline q DELETE l2`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; FST; SND] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_DELETE] THEN
  ASM_SIMP_TAC[FINITE_DELETE; VSUM_CONST; CARD_DELETE; ADD_SUB;
               COMPLEX_CMUL; VSUM_DELETE; ETA_AX] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let MGSR_THREE_LINES = prove
 (`!q a b. prime q
           ==> ?c. c IN cuspidal_projline q /\ ~(c = a) /\ ~(c = b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ ~q /\ ~r) <=> p ==> q \/ r`]) THEN
  MP_TAC(ISPECL
   [`cuspidal_projline q`; `{a:int^2->bool,b}`] CARD_SUBSET) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_INSERT;
                    NOT_IN_EMPTY];
    MP_TAC(ISPECL [`a:int^2->bool`; `{b:int^2->bool}`]
      (CONJUNCT2 CARD_CLAUSES)) THEN
    REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= q` THEN COND_CASES_TAC THEN ARITH_TAC]);;

let MGSR_VSUM_CONSTANT = prove
 (`!(P:L->bool) n (f:L->complex) a.
        FINITE P /\ CARD P = n /\
        (!a b. a IN P /\ b IN P ==> f a = f b) /\ a IN P
        ==> vsum P f = Cx(&n) * f a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `vsum P (\x:L. (f:L->complex) a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]]);;

(* The linear algebra of the two averaging operators on a function           *)
(* u(first line) + v(second line): if one of the two acts as 0, then         *)
(* u(a) + v(b) = 0 for all pairs of distinct lines.                          *)
let MGSR_LINES_ALGEBRA = prove
 (`!(P:L->bool) n (u:L->complex) v d1 d2.
        FINITE P /\ CARD P = n + 1 /\ 2 <= n /\
        (!a b. ?c. c IN P /\ ~(c = a) /\ ~(c = b)) /\
        (!a b. a IN P /\ b IN P /\ ~(a = b)
               ==> Cx(&n) * u a + (vsum P v - v a) = d1 * (u a + v b)) /\
        (!a b. a IN P /\ b IN P /\ ~(a = b)
               ==> (vsum P u - u b) + Cx(&n) * v b = d2 * (u a + v b)) /\
        (d1 = Cx(&0) \/ d2 = Cx(&0))
        ==> !a b. a IN P /\ b IN P /\ ~(a = b) ==> u a + v b = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "three")
     (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2")
       (LABEL_TAC "dz"))))))) THEN
  SUBGOAL_THEN `~(Cx(&n) = Cx(&0)) /\ ~(Cx(&n) * Cx(&n) = Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ;
                MULT_EQ_1] THEN
    UNDISCH_TAC `2 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:L. ~(d1 = Cx(&0)) /\ a IN P /\ b IN P
            ==> (v:L->complex) a = v b`
  (LABEL_TAC "c1") THENL
   [MAP_EVERY X_GEN_TAC [`a:L`; `b:L`] THEN STRIP_TAC THEN
    USE_THEN "three" (X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o
      SPECL [`a:L`; `b:L`]) THEN
    USE_THEN "s1" (MP_TAC o SPECL [`c:L`; `a:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "s1" (MP_TAC o SPECL [`c:L`; `b:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(d1 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:L. ~(d2 = Cx(&0)) /\ a IN P /\ b IN P
            ==> (u:L->complex) a = u b`
  (LABEL_TAC "c2") THENL
   [MAP_EVERY X_GEN_TAC [`a:L`; `b:L`] THEN STRIP_TAC THEN
    USE_THEN "three" (X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o
      SPECL [`a:L`; `b:L`]) THEN
    USE_THEN "s2" (MP_TAC o SPECL [`a:L`; `c:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "s2" (MP_TAC o SPECL [`b:L`; `c:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(d2 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:L. d1 = Cx(&0) /\ a IN P
          ==> (v:L->complex) a = Cx(&n) * u a + vsum P v`
  (LABEL_TAC "c3") THENL
   [X_GEN_TAC `a:L` THEN STRIP_TAC THEN
    USE_THEN "three" (X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o
      SPECL [`a:L`; `a:L`]) THEN
    USE_THEN "s1" (MP_TAC o SPECL [`a:L`; `c:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:L. d2 = Cx(&0) /\ b IN P
          ==> (u:L->complex) b = Cx(&n) * v b + vsum P u`
  (LABEL_TAC "c4") THENL
   [X_GEN_TAC `b:L` THEN STRIP_TAC THEN
    USE_THEN "three" (X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC o
      SPECL [`b:L`; `b:L`]) THEN
    USE_THEN "s2" (MP_TAC o SPECL [`c:L`; `b:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b:L. a IN P /\ b IN P ==> (u:L->complex) a = u b`
  (LABEL_TAC "uc") THENL
   [MAP_EVERY X_GEN_TAC [`a:L`; `b:L`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `d2 = Cx(&0)` THENL
     [ALL_TAC; USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    USE_THEN "c4" (MP_TAC o SPEC `a:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "c4" (MP_TAC o SPEC `b:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `d1 = Cx(&0)` THENL
     [USE_THEN "c3" (MP_TAC o SPEC `a:L`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c3" (MP_TAC o SPEC `b:L`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(Cx(&n) * Cx(&n) = Cx(&1))` THEN
      CONV_TAC COMPLEX_FIELD;
      USE_THEN "c1" (MP_TAC o SPECL [`a:L`; `b:L`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b:L. a IN P /\ b IN P ==> (v:L->complex) a = v b`
  (LABEL_TAC "vc") THENL
   [MAP_EVERY X_GEN_TAC [`a:L`; `b:L`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `d1 = Cx(&0)` THENL
     [ALL_TAC; USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    USE_THEN "c3" (MP_TAC o SPEC `a:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "c3" (MP_TAC o SPEC `b:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "uc" (MP_TAC o SPECL [`a:L`; `b:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:L`; `b:L`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:L->bool`; `n + 1`; `u:L->complex`; `a:L`]
    MGSR_VSUM_CONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`P:L->bool`; `n + 1`; `v:L->complex`; `b:L`]
    MGSR_VSUM_CONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
  USE_THEN "dz" (DISJ_CASES_THEN ASSUME_TAC) THENL
   [USE_THEN "c3" (MP_TAC o SPEC `b:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "uc" (MP_TAC o SPECL [`b:L`; `a:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(&n) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    USE_THEN "c4" (MP_TAC o SPEC `a:L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "vc" (MP_TAC o SPECL [`a:L`; `b:L`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(&n) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* On a simple type an operator with an invariant kernel acts as a scalar.   *)
let MGSR_KERNEL_SCALAR = prove
 (`!q wt (kf:(int^2->bool)#(int^2->bool)->
             (int^2->bool)#(int^2->bool)->complex).
        prime q /\ mgs_simple_type q wt /\
        (!s x y. s IN group_carrier
                       (general_linear_group (integer_mod_ring q)) /\
                 x IN ml_line_pairs q /\ y IN ml_line_pairs q
                 ==> kf (mgs_pairs_act q s x) (mgs_pairs_act q s y) =
                     kf x y)
        ==> ?d. !y x. y IN wt /\ x IN ml_line_pairs q
                      ==> vsum (ml_line_pairs q) (\z. kf x z * y z) =
                          d * y x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[mgs_simple_type] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\ph. RESTRICTION (ml_line_pairs q)
          (\x. vsum (ml_line_pairs q)
                (\z. (kf:(int^2->bool)#(int^2->bool)->
                         (int^2->bool)#(int^2->bool)->complex) x z *
                     ph z))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MGSR_HOM_RESTRICT THEN MATCH_MP_TAC MGSR_KERNEL_HOM THEN
    ASM_REWRITE_TAC[MGSP_PAIRS_ACTION] THEN
    MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
    ASM_REWRITE_TAC[mgs_torus_set] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:complex` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`y:(int^2->bool)#(int^2->bool)->complex`;
    `x:(int^2->bool)#(int^2->bool)`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:(int^2->bool)#(int^2->bool)` o
    C MATCH_MP
     (ASSUME `(y:(int^2->bool)#(int^2->bool)->complex) IN wt`)) THEN
  ASM_SIMP_TAC[RESTRICTION; MGSA_SMUL_AT]);;

(* A function of the form u(first line) + v(second line) in a simple type    *)
(* is 0: the two operators "sum over the pairs with the same first line"     *)
(* and "with the same second line" act on the type as scalars; if both       *)
(* scalars are not 0 every function of the type is constant, against the     *)
(* definition; otherwise the linear algebra of MGSR_LINES_ALGEBRA applies.   *)
let MGSR_LINE_FUNCTIONS_ZERO = prove
 (`!q wt ph (u:(int^2->bool)->complex) v.
        prime q /\ mgs_simple_type q wt /\ ph IN wt /\
        (!x. x IN ml_line_pairs q ==> ph x = u(FST x) + v(SND x))
        ==> !x. x IN ml_line_pairs q ==> ph x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN MP_TAC th)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uv")))) THEN
  REWRITE_TAC[mgs_simple_type] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nt")))) THEN
  ASSUME_TAC(SPEC `q:num` MGSP_PAIRS_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o MATCH_MP MGSR_GSUB_FACTS) THEN
  MP_TAC(ISPECL
   [`q:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `\(x:(int^2->bool)#(int^2->bool)) (z:(int^2->bool)#(int^2->bool)).
        if FST x = FST z then Cx(&1) else Cx(&0)`]
   MGSR_KERNEL_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MGSR_PAIRS_FST_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:complex` (LABEL_TAC "r1")) THEN
  MP_TAC(ISPECL
   [`q:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `\(x:(int^2->bool)#(int^2->bool)) (z:(int^2->bool)#(int^2->bool)).
        if SND x = SND z then Cx(&1) else Cx(&0)`]
   MGSR_KERNEL_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MGSR_PAIRS_FST_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:complex` (LABEL_TAC "r2")) THEN
  SUBGOAL_THEN
   `!a b. a IN cuspidal_projline q /\ b IN cuspidal_projline q /\ ~(a = b)
          ==> Cx(&q) * (u:(int^2->bool)->complex) a +
              (vsum (cuspidal_projline q) v - v a) =
              d1 * (u a + v b)`
  (LABEL_TAC "s1") THENL
   [MAP_EVERY X_GEN_TAC [`a:int^2->bool`; `b:int^2->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a:int^2->bool,b:int^2->bool) IN ml_line_pairs q`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ml_line_pairs; IN_ELIM_THM; FST; SND]; ALL_TAC] THEN
    REMOVE_THEN "r1" (MP_TAC o SPECL
     [`ph:(int^2->bool)#(int^2->bool)->complex`;
      `(a:int^2->bool,b:int^2->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`q:num`; `u:(int^2->bool)->complex`; `v:(int^2->bool)->complex`;
      `a:int^2->bool`] MGSR_LINE_SUM_FST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `z:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN cuspidal_projline q /\ b IN cuspidal_projline q /\ ~(a = b)
          ==> (vsum (cuspidal_projline q) (u:(int^2->bool)->complex) -
               u b) + Cx(&q) * v b =
              d2 * (u a + v b)`
  (LABEL_TAC "s2") THENL
   [MAP_EVERY X_GEN_TAC [`a:int^2->bool`; `b:int^2->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a:int^2->bool,b:int^2->bool) IN ml_line_pairs q`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ml_line_pairs; IN_ELIM_THM; FST; SND]; ALL_TAC] THEN
    REMOVE_THEN "r2" (MP_TAC o SPECL
     [`ph:(int^2->bool)#(int^2->bool)->complex`;
      `(a:int^2->bool,b:int^2->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`q:num`; `u:(int^2->bool)->complex`; `v:(int^2->bool)->complex`;
      `b:int^2->bool`] MGSR_LINE_SUM_SND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `z:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `d1 = Cx(&0) \/ d2 = Cx(&0)` THENL
   [MP_TAC(ISPECL
     [`cuspidal_projline q`; `q:num`; `u:(int^2->bool)->complex`;
      `v:(int^2->bool)->complex`; `d1:complex`; `d2:complex`]
     MGSR_LINES_ALGEBRA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC MGSR_THREE_LINES THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN
    DISCH_TAC THEN
    USE_THEN "uv" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:(int^2->bool)#(int^2->bool)) IN ml_line_pairs q` THEN
    REWRITE_TAC[ml_line_pairs; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM]) THEN
  USE_THEN "nt" (fun th ->
    MP_TAC th THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
  SUBGOAL_THEN
   `!y x x'. y IN wt /\ x IN ml_line_pairs q /\ x' IN ml_line_pairs q /\
             FST x = FST x'
             ==> (y:(int^2->bool)#(int^2->bool)->complex) x = y x'`
  (LABEL_TAC "f1") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "r1" (fun th ->
      MP_TAC(SPECL [`y:(int^2->bool)#(int^2->bool)->complex`;
                    `x:(int^2->bool)#(int^2->bool)`] th) THEN
      MP_TAC(SPECL [`y:(int^2->bool)#(int^2->bool)->complex`;
                    `x':(int^2->bool)#(int^2->bool)`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(d1 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x x'. y IN wt /\ x IN ml_line_pairs q /\ x' IN ml_line_pairs q /\
             SND x = SND x'
             ==> (y:(int^2->bool)#(int^2->bool)->complex) x = y x'`
  (LABEL_TAC "f2") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "r2" (fun th ->
      MP_TAC(SPECL [`y:(int^2->bool)#(int^2->bool)->complex`;
                    `x:(int^2->bool)#(int^2->bool)`] th) THEN
      MP_TAC(SPECL [`y:(int^2->bool)#(int^2->bool)->complex`;
                    `x':(int^2->bool)#(int^2->bool)`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(d2 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x x'. y IN wt /\ x IN ml_line_pairs q /\ x' IN ml_line_pairs q
             ==> (y:(int^2->bool)#(int^2->bool)->complex) x = y x'`
  (LABEL_TAC "const") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`q:num`; `FST(x:(int^2->bool)#(int^2->bool))`;
      `FST(x':(int^2->bool)#(int^2->bool))`] MGSR_THREE_LINES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int^2->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(FST(x:(int^2->bool)#(int^2->bool)),c:int^2->bool) IN
      ml_line_pairs q /\
      (FST(x':(int^2->bool)#(int^2->bool)),c) IN ml_line_pairs q`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:(int^2->bool)#(int^2->bool)) IN ml_line_pairs q` THEN
      UNDISCH_TAC `(x':(int^2->bool)#(int^2->bool)) IN ml_line_pairs q` THEN
      ASM_REWRITE_TAC[ml_line_pairs; IN_ELIM_THM; FST; SND] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(y:(int^2->bool)#(int^2->bool)->complex)
      (FST(x:(int^2->bool)#(int^2->bool)),c:int^2->bool)` THEN
    CONJ_TAC THENL
     [USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(y:(int^2->bool)#(int^2->bool)->complex)
      (FST(x':(int^2->bool)#(int^2->bool)),c:int^2->bool)` THEN
    CONJ_TAC THENL
     [USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SND];
      USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:int^2^2`; `y:(int^2->bool)#(int^2->bool)->complex`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ml_line_pairs q`; `complex_ring`] PERMUTATION_MODULE_EQ) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`; `s:int^2^2`;
    `y:(int^2->bool)#(int^2->bool)->complex`;
    `x:(int^2->bool)#(int^2->bool)`] MGSA_FUN_ACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "const" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_action]) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

the_interface := mg_s_ratlib_saved_interface;;
type_invention_error := mg_s_ratlib_saved_tie;;
