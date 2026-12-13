(* ========================================================================= *)
(* Pure tensors at the complex places for cyclic base change of GL2          *)
(* (Langlands-Tunnell): over a                                               *)
(* number field k without real places, the pure tensor                       *)
(*   cbd_arch_pure_tensor k f x = PROD_w f w (x at the embedding of w)       *)
(* of smooth, compactly supported functions f w on GL2(C), one for each      *)
(* infinite place w, as an element of the archimedean algebra; its behaviour *)
(* under the fibre integral of the split complex places and under the        *)
(* transport by an automorphism.                                             *)
(*                                                                           *)
(* Main results.                                                             *)
(*                                                                           *)
(*   LS_ARCH_TENSOR_SU2: if the f w are invariant on both sides under the    *)
(*     unitary matrices of determinant 1, the pure tensor is in the algebra  *)
(*     cbd_arch_algebra k (cbd_ktypes k) (it is an archimedean test factor,  *)
(*     bi-finite of the trivial type).                                       *)
(*   LS_ARCH_TENSOR: if the f w are invariant under U(2) on both sides, the  *)
(*     pure tensor is moreover arch_bi_invariant.                            *)
(*   LS_ARCH_TRANSPORT_CUTOFF: for any number field l and an automorphism sg *)
(*     of l over k, the composition of an element of the algebra with the    *)
(*     transport by sg, cut off outside GL2 of the infinite adeles, is in    *)
(*     the algebra, and bi-invariant if the element is.                      *)
(*   LS_TRANSPORT_ACCEPTED: the same for cbd_arch_accepted l (the transport  *)
(*     permutes the infinite places: LSKT_TRANSPORT_TENSOR).                 *)
(*   LS_K3_BC_TENSOR: for a cyclic extension l of k of prime degree, an      *)
(*     embedding iota of l into the infinite adeles of k over k and a Haar   *)
(*     measure m of GL2(C), the fibre integral cbd_split_arch_bc of a pure   *)
(*     tensor over l is a constant a * c, c > 0 independent of the tensor,   *)
(*     times the pure tensor over k of the iterated convolutions for m of    *)
(*     the components at the places above each place of k, in the order of   *)
(*     ANY list that enumerates them. (With the associativity of the         *)
(*     convolution on GL2(C), CR_GL2C_CONV_ASSOC of                          *)
(*     FLT/cbd_real_conv_assoc.ml.)                                          *)
(*   LSKT_K3_TENSOR_SCALE: the same for the named partner                    *)
(*     cbd_split_arch_partner, when the chosen constant cbd_split_arch_scale *)
(*     is positive (the statement LS_K3_TENSOR follows with                  *)
(*     LS_K3_SCALE).                                                         *)
(*                                                                           *)
(* Method. The infinite adele ring of k is, through the chosen embeddings    *)
(* of the places, a product of copies of C (LSKT_COORD_RING), so GL2 of it   *)
(* is a product of copies of GL2(C) as a topological group (LSKT_COORD_GL,   *)
(* by GENERAL_LINEAR_GROUP_INVERSE_RING_MAPS of FLT/cbd_split_tensor.ml      *)
(* and the product ring theorems of FLT/localhaar.ml). The family of all     *)
(* functions that agree on GL2 with a finite sum of pure tensors of smooth   *)
(* compactly supported functions is closed under the derivatives along       *)
(* lines (product rule), which is the smoothness of is_arch_test_factor;     *)
(* the K-type is read off place by place from the inclusions                 *)
(* arch_inf_gl_incl_at. The transport by an automorphism sg carries the      *)
(* inclusion at a place to the inclusion at another place of the same kind   *)
(* (of the same matrix or of its conjugate), so it keeps the K-types         *)
(* cbd_ktypes; on pure tensors of functions invariant under U(2) it permutes *)
(* the components (such a function takes the same value at an invertible     *)
(* matrix and at its conjugate).                                             *)
(*                                                                           *)
(* The fibre integral. The point cbd_split_arch_point is the inverse of the  *)
(* coordinates of SPM_THETA_GL_ISO (FLT/archsplittheta.ml), so the pure      *)
(* tensor over l at the point with the components t j is the product over j  *)
(* of pure tensors over k at t j, of the components at the places W v j      *)
(* above the places v of k (LSKT_SPLIT_PLACES), and the fibre integral is an *)
(* iterated convolution on GL2 of the infinite adeles of k (LSKT_BC_FIBRE,   *)
(* by PI_MEASURE_TENSOR_FIBRE_INTEGRAL_LIST of FLT/cbd_split_tensor.ml).     *)
(* The convolution of two pure tensors there is a positive constant times    *)
(* the pure tensor of the convolutions on GL2(C) (LSKT_TENSOR_CONV: Haar     *)
(* measure in the coordinates of LSKT_COORD_GL and the integral of a tensor  *)
(* over pi_measure), the convolution on GL2(C) of functions invariant under  *)
(* U(2) on both sides is commutative (LSKT_GL2C_CONV_COMM: the Gelfand trick *)
(* with the transposition, ANTI_INVOLUTION_HAAR_CONV_KER_COMM of work/       *)
(* convantiinvol.ml) and associative, so the fold over the places above v    *)
(* does not depend on their order (ITLIST_OP_SAME_SET).                      *)
(*                                                                           *)
(* The file sets the numeral priorities after its needs lines and restores   *)
(* the interface at the end; type_invention_error is switched off for the    *)
(* needs lines (files of the tree print such warnings) and on for the text.  *)
(* ========================================================================= *)

let cbd_split_tensors_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/archsplitk3.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_conv.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
type_invention_error := false;;
needs "Multivariate/iterated_differences.ml";;

(* CR_GL2C_CONV_ASSOC.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_real_conv_assoc.ml";;
needs "Library/galois_lemmas.ml";;
type_invention_error := true;;

let cbd_split_tensors_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 0. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Finitely many conditions, each valid on an interval around 0, hold on     *)
(* a common interval.                                                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_COMMON_RADIUS = prove
 (`!(s:X->bool) (p:X->real->bool).
     FINITE s /\
     (!x. x IN s ==> ?d. &0 < d /\ !t. abs t < d ==> p x t)
     ==> ?d. &0 < d /\ !x t. x IN s /\ abs t < d ==> p x t`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:X->bool`,`s:X->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2:real` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; IN_INSERT] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product rule for a finite product of complex functions of one         *)
(* real variable (the rule for finite sums is                                *)
(* HAS_VECTOR_DERIVATIVE_VSUM of Multivariate/iterated_differences.ml).      *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_CPRODUCT = prove
 (`!(s:K->bool) (f:K->real^1->complex) (f':K->complex) (a:real^1).
     FINITE s /\
     (!i. i IN s ==> (f i has_vector_derivative f' i) (at a))
     ==> ((\t. cproduct s (\i. f i t)) has_vector_derivative
          vsum s (\v. cproduct s (\i. if i = v then f' v else f i a)))
         (at a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES; NOT_IN_EMPTY;
                HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v0:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vsum (v0 INSERT s)
      (\v:K. cproduct (v0 INSERT s)
               (\i. if i = v then (f':K->complex) v
                    else (f:K->real^1->complex) i a)) =
    f v0 a *
    vsum s (\v. cproduct s (\i. if i = v then f' v else f i a)) +
    f' v0 * cproduct s (\i. f i a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES; CPRODUCT_CLAUSES] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(p1:complex) = p2 /\ s1 = c * s2
      ==> b * p1 + s1 = c * s2 + b * p2`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `v:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`;
    `(f:K->real^1->complex) v0`;
    `\t:real^1. cproduct s (\i:K. (f:K->real^1->complex) i t)`;
    `(f':K->complex) v0`;
    `vsum s (\v:K. cproduct s
                    (\i. if i = v then (f':K->complex) v
                         else (f:K->real^1->complex) i a))`;
    `a:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* A finite product of complex numbers under a bijection given by a pair     *)
(* of mutually inverse maps (the product form of                             *)
(* ITERATE_EQ_GENERAL_INVERSES).                                             *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_EQ_GENERAL_INVERSES = prove
 (`!(s:K->bool) (t:L->bool) (f:K->complex) (g:L->complex) h k.
     (!y. y IN t ==> k y IN s /\ h(k y) = y) /\
     (!x. x IN s ==> h x IN t /\ k(h x) = x /\ g(h x) = f x)
     ==> cproduct s f = cproduct t g`,
  REWRITE_TAC[cproduct] THEN
  MATCH_MP_TAC ITERATE_EQ_GENERAL_INVERSES THEN
  REWRITE_TAC[MONOIDAL_COMPLEX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* An iterated finite product of complex numbers as the product over the     *)
(* image of an injective map of two variables.                               *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_CPRODUCT_IMAGE = prove
 (`!(s:K->bool) (t:L->bool) (w:K->L->M) (g:M->complex).
     FINITE s /\ FINITE t /\
     (!i j i' j'. i IN s /\ j IN t /\ i' IN s /\ j' IN t /\ w i j = w i' j'
                  ==> i = i' /\ j = j')
     ==> cproduct s (\i. cproduct t (\j. g (w i j))) =
         cproduct {w i j | i IN s /\ j IN t} g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:K->bool`; `\i:K. (t:L->bool)`;
    `\(i:K) (j:L). (g:M->complex) (w i j)`]
   (MATCH_MP ITERATE_ITERATE_PRODUCT MONOIDAL_COMPLEX_MUL)) THEN
  ASM_REWRITE_TAC[GSYM cproduct] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{(w:K->L->M) i j | i IN s /\ j IN t} =
    IMAGE (\(i,j). w i j) {i,j | i IN s /\ j IN t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                IN_ELIM_PAIR_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(i:K,j:L). (w:K->L->M) i j`; `g:M->complex`;
    `{i,j | (i:K) IN s /\ (j:L) IN t}`] CPRODUCT_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Folds ITLIST (\w acc. op (u w) acc) of an operation op that is            *)
(* commutative and left-commutative on a class P closed under it (no         *)
(* neutral element is assumed, so this is not iterate): the fold over a      *)
(* nonempty list with pairwise distinct entries, started at the head, only   *)
(* depends on the set of the entries.                                        *)
(* ------------------------------------------------------------------------- *)

let ITLIST_OP_CLOSED = prove
 (`!(op:X->X->X) (P:X->bool) (u:W->X).
     (!a b. P a /\ P b ==> P (op a b))
     ==> !l b. (!w. MEM w l ==> P (u w)) /\ P b
               ==> P (ITLIST (\w acc. op (u w) acc) l b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

let ITLIST_OP_LEFT_COMMUTE = prove
 (`!(op:X->X->X) (P:X->bool) (u:W->X).
     (!a b. P a /\ P b ==> P (op a b)) /\
     (!a b c. P a /\ P b /\ P c ==> op a (op b c) = op b (op a c))
     ==> !l x b. (!w. MEM w l ==> P (u w)) /\ P x /\ P b
                 ==> op x (ITLIST (\w acc. op (u w) acc) l b) =
                     ITLIST (\w acc. op (u w) acc) l (op x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`] ITLIST_OP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN ASM_SMT_TAC[]);;

let ITLIST_OP_CONS_HD_TL = prove
 (`!(op:X->X->X) (P:X->bool) (u:W->X).
     (!a b. P a /\ P b ==> P (op a b)) /\
     (!a b. P a /\ P b ==> op a b = op b a) /\
     (!a b c. P a /\ P b /\ P c ==> op a (op b c) = op b (op a c))
     ==> !l x. ~(l = []) /\ (!w. MEM w l ==> P (u w)) /\ P (u x)
               ==> ITLIST (\w acc. op (u w) acc) l (u x) =
                   op (u x)
                      (ITLIST (\w acc. op (u w) acc) (TL l) (u (HD l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`]
    ITLIST_OP_LEFT_COMMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; TL; ITLIST; MEM] THEN ASM_SMT_TAC[]);;

let ITLIST_OP_MOVE_FRONT = prove
 (`!(op:X->X->X) (P:X->bool) (u:W->X).
     (!a b. P a /\ P b ==> P (op a b)) /\
     (!a b. P a /\ P b ==> op a b = op b a) /\
     (!a b c. P a /\ P b /\ P c ==> op a (op b c) = op b (op a c))
     ==> !la lb x.
           ~(APPEND la lb = []) /\
           (!w. MEM w la ==> P (u w)) /\ (!w. MEM w lb ==> P (u w)) /\
           P (u x)
           ==> ITLIST (\w acc. op (u w) acc)
                 (TL (APPEND la (CONS x lb)))
                 (u (HD (APPEND la (CONS x lb)))) =
               op (u x)
                  (ITLIST (\w acc. op (u w) acc) (TL (APPEND la lb))
                     (u (HD (APPEND la lb))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`] ITLIST_OP_CLOSED) THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`]
    ITLIST_OP_LEFT_COMMUTE) THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`]
    ITLIST_OP_CONS_HD_TL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; HD; TL; NOT_CONS_NIL; ITLIST_APPEND; ITLIST; MEM] THEN
  ASM_SMT_TAC[]);;

let MEM_SPLIT_APPEND = prove
 (`!(x:W) l. MEM x l ==> ?la lb. l = APPEND la (CONS x lb)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`[]:W list`; `t:W list`] THEN
    ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `la:W list` (X_CHOOSE_THEN `lb:W list`
      SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:W) la`; `lb:W list`] THEN
    REWRITE_TAC[APPEND]]);;

let ITLIST_OP_SAME_SET = prove
 (`!(op:X->X->X) (P:X->bool) (u:W->X).
     (!a b. P a /\ P b ==> P (op a b)) /\
     (!a b. P a /\ P b ==> op a b = op b a) /\
     (!a b c. P a /\ P b /\ P c ==> op a (op b c) = op b (op a c))
     ==> !l1 l2.
           ~(l1 = []) /\ ~(l2 = []) /\
           PAIRWISE (\w w'. ~(w = w')) l1 /\
           PAIRWISE (\w w'. ~(w = w')) l2 /\
           (!w. MEM w l1 <=> MEM w l2) /\ (!w. MEM w l1 ==> P (u w))
           ==> ITLIST (\w acc. op (u w) acc) (TL l1) (u (HD l1)) =
               ITLIST (\w acc. op (u w) acc) (TL l2) (u (HD l2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`]
    ITLIST_OP_MOVE_FRONT) THEN
  MP_TAC(ISPECL [`op:X->X->X`; `P:X->bool`; `u:W->X`]
    ITLIST_OP_CONS_HD_TL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cons") THEN DISCH_THEN(LABEL_TAC "move") THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  X_GEN_TAC `l2:W list` THEN
  REWRITE_TAC[HD; TL; PAIRWISE; MEM; GSYM ALL_MEM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:W`; `l2:W list`] MEM_SPLIT_APPEND) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `la:W list` (X_CHOOSE_THEN `lb:W list`
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [PAIRWISE_APPEND; PAIRWISE; MEM_APPEND; MEM; GSYM ALL_MEM]) THEN
  ASM_CASES_TAC `t:W list = []` THENL
   [SUBGOAL_THEN `la:W list = [] /\ lb:W list = []`
     (fun th -> ASM_REWRITE_TAC[th; APPEND; HD; TL; ITLIST]) THEN
    UNDISCH_TAC `t:W list = []` THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN
    CONJ_TAC THEN MATCH_MP_TAC(MESON[list_CASES; MEM]
     `!l:W list. (!w. ~(MEM w l)) ==> l = []`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(APPEND la lb:W list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[APPEND_EQ_NIL] THEN
    MP_TAC(ISPEC `t:W list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:W` (X_CHOOSE_THEN `t0:W list`
      SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "cons" (MP_TAC o SPECL [`t:W list`; `h:W`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "move" (MP_TAC o SPECL [`la:W list`; `lb:W list`; `h:W`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[PAIRWISE_APPEND; MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

let ITLIST_MAP = prove
 (`!(f:L->M->M) (g:K->L) l b.
     ITLIST f (MAP g l) b = ITLIST (\x a. f (g x) a) l b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; ITLIST]);;
(* ------------------------------------------------------------------------- *)
(* A group with a Haar measure m1 that is, as a topological group, a         *)
(* finite power of a second countable group with Haar measure m: integrals   *)
(* for m1 are a positive constant times the integrals in coordinates for     *)
(* pi_measure (the argument of SPM_K3_PUSH_SCALE of FLT/archsplitorbit.ml    *)
(* for any coordinates).                                                     *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_POWER_COORDINATES_INTEGRAL = prove
 (`!(G1:X group) (top1:X topology) (m1:X measure_space)
    (G:Y group) (top:Y topology) (m:Y measure_space) r (th:X->num->Y).
     haar_measure G1 top1 m1 /\ haar_measure G top m /\
     second_countable top /\
     group_isomorphism (G1,product_group (0..r) (\j:num. G)) th /\
     homeomorphic_map (top1,product_topology (0..r) (\j:num. top)) th
     ==> ?c. &0 < c /\
             !(f:(num->Y)->real^N).
               borel_measurable_map
                 (product_topology (0..r) (\j:num. top),euclidean) f
               ==> (measure_integrable m1 (f o th) <=>
                    measure_integrable (pi_measure r m) f) /\
                   measure_integral m1 (f o th) =
                   c % measure_integral (pi_measure r m) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..r) (\j:num. (G:Y group)))
      (product_topology (0..r) (\j:num. (top:Y topology)))
      (pi_measure r (m:Y measure_space))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SPM_PI_MEASURE_HAAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..r) (\j:num. (G:Y group)))
      (product_topology (0..r) (\j:num. (top:Y topology)))
      (pushforward_measure (th:X->num->Y)
         (group_carrier (product_group (0..r) (\j:num. (G:Y group))))
         (m1:X measure_space))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G1:X group`; `top1:X topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `second_countable (product_topology (0..r) (\j:num. (top:Y topology)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:X group`; `top1:X topology`; `m1:X measure_space`]
    HAAR_MEASURE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pg = product_group (0..r) (\j:num. (G:Y group))` THEN
  ABBREV_TAC `pt = product_topology (0..r) (\j:num. (top:Y topology))` THEN
  MP_TAC(ISPECL
   [`pg:(num->Y)group`; `pt:(num->Y)topology`;
    `pi_measure r (m:Y measure_space)`;
    `pushforward_measure (th:X->num->Y) (group_carrier (pg:(num->Y)group))
       (m1:X measure_space)`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:(num->Y)->real^N` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`th:X->num->Y`; `group_carrier (pg:(num->Y)group)`;
    `m1:X measure_space`; `f:(num->Y)->real^N`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_isomorphism (G1:X group,pg:(num->Y)group) (th:X->num->Y)` THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun t -> REWRITE_TAC[GSYM t]) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_BOREL_SCALED_MEASURE THEN
  EXISTS_TAC `pt:(num->Y)topology` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `haar_measure (pg:(num->Y)group) pt
      (pushforward_measure (th:X->num->Y) (group_carrier pg)
         (m1:X measure_space))` THEN
  UNDISCH_TAC
   `haar_measure (pg:(num->Y)group) pt (pi_measure r (m:Y measure_space))`
  THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral over pi_measure of a pure tensor of continuous functions     *)
(* with compact support is the product of the integrals                      *)
(* (PI_MEASURE_TENSOR_FIBRE_INTEGRAL of FLT/cbd_split_tensor.ml with the     *)
(* constant function 1 as last function).                                    *)
(* ------------------------------------------------------------------------- *)

let ITLIST_CMUL_BASE = prove
 (`!(u:K->complex) l b.
     ITLIST (\q acc. u q * acc) l b =
     ITLIST (\q acc. u q * acc) l (Cx(&1)) * b`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; COMPLEX_MUL_LID] THEN X_GEN_TAC `b:complex` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SPEC `b:complex` th]) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let ITLIST_CMUL_LIST_OF_SEQ = prove
 (`!(u:num->complex) r.
     ITLIST (\q acc. u q * acc) (list_of_seq (\j:num. j) (r + 1)) (Cx(&1)) =
     cproduct (0..r) u`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `0 + 1 = SUC 0`; list_of_seq; APPEND; ITLIST;
                CPRODUCT_CLAUSES_NUMSEG; COMPLEX_MUL_RID];
    REWRITE_TAC[ARITH_RULE `SUC r + 1 = SUC(r + 1)`] THEN
    REWRITE_TAC[list_of_seq; ITLIST_APPEND; ITLIST] THEN
    ONCE_REWRITE_TAC[ITLIST_CMUL_BASE] THEN
    ASM_REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0; COMPLEX_MUL_RID;
                    ARITH_RULE `r + 1 = SUC r`]]);;

let PI_MEASURE_TENSOR_PRODUCT_INTEGRAL =
  let lemma = prove
   (`!m (f:X->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]))
  in
  prove
 (`!(G:Y group) (top:Y topology) (m0:Y measure_space) (hj:num->Y->complex) r.
     haar_measure G top m0 /\ second_countable top /\
     (!j. j <= r
          ==> measure_integrable m0 (hj j) /\
              continuous_map (top,euclidean) (hj j) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> hj j x = Cx(&0))
     ==> measure_integrable (pi_measure r m0)
           (\c. cproduct (0..r) (\j. hj j (c j))) /\
         measure_integral (pi_measure r m0)
           (\c. cproduct (0..r) (\j. hj j (c j))) =
         cproduct (0..r) (\j. measure_integral m0 (hj j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hj"))) THEN
  MP_TAC(ISPECL [`G:Y group`; `top:Y topology`; `m0:Y measure_space`]
    HAAR_MEASURE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `ql = list_of_seq (\j:num. j) (r + 1)` THEN
  SUBGOAL_THEN
   `LENGTH (ql:num list) = r + 1 /\ ~(ql = []) /\
    (!j. j <= r ==> EL j ql = j) /\ (!q. MEM q ql ==> q <= r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ql" THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_LIST_OF_SEQ; MEM_EXISTS_EL] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `j <= r ==> j < r + 1`];
      GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN UNDISCH_TAC `i < r + 1` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:num->Y. cproduct (0..r) (\j. (hj:num->Y->complex) (EL j ql) (c j)) =
               cproduct (0..r) (\j. hj j (c j))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean) (\x:Y. Cx(&1)) /\
    group_id G IN group_carrier (G:Y group)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. MEM q (ql:num list)
        ==> continuous_map (top,euclidean) ((hj:num->Y->complex) q) /\
            ?s. compact_in top s /\
                !x. x IN topspace top /\ ~(x IN s) ==> hj q x = Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hj" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G:Y group`; `top:Y topology`; `m0:Y measure_space`;
      `hj:num->Y->complex`; `\x:Y. Cx(&1)`; `ql:num list`; `r:num`;
      `group_id (G:Y group)`] PI_MEASURE_TENSOR_INTEGRABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:Y group`; `top:Y topology`; `m0:Y measure_space`;
    `hj:num->Y->complex`; `\x:Y. Cx(&1)`]
   PI_MEASURE_TENSOR_FIBRE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ql:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_id (G:Y group)`) THEN
  ASM_REWRITE_TAC[ADD_SUB; COMPLEX_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!l. (!q. MEM q l ==> measure_integrable m0 ((hj:num->Y->complex) q))
        ==> !z. z IN group_carrier (G:Y group)
                ==> ITLIST
                     (\q acc x.
                        if x IN group_carrier G
                        then measure_integral m0
                              (\y. hj q y *
                                   acc (group_mul G (group_inv G y) x))
                        else Cx(&0)) l (\x. Cx(&1)) z =
                    ITLIST (\q acc. measure_integral m0 (hj q) * acc)
                           l (Cx(&1))`
  (MP_TAC o SPEC `ql:num list`) THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THEN
    DISCH_THEN(LABEL_TAC "int") THEN X_GEN_TAC `z:Y` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (m0:Y measure_space)
        (\y. ITLIST (\q acc. measure_integral m0
                               ((hj:num->Y->complex) q) * acc)
                    t (Cx(&1)) * hj (h:num) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lemma THEN X_GEN_TAC `y:Y` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MP_TAC(ISPECL
       [`m0:Y measure_space`; `(hj:num->Y->complex) h`;
        `ITLIST (\q acc. measure_integral (m0:Y measure_space)
                           ((hj:num->Y->complex) q) * acc)
                t (Cx(&1))`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ANTS_TAC THENL
       [USE_THEN "int" MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hj" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `group_id (G:Y group)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "ql" THEN
  MATCH_ACCEPT_TAC(BETA_RULE(ISPEC
   `\j:num. measure_integral (m0:Y measure_space) ((hj:num->Y->complex) j)`
   ITLIST_CMUL_LIST_OF_SEQ)));;

(* ------------------------------------------------------------------------- *)
(* A continuous complex function with compact support is integrable for      *)
(* a Haar measure of a second countable group                                *)
(* (PI_MEASURE_TENSOR_INTEGRABLE of FLT/cbd_split_tensor.ml for one          *)
(* factor).                                                                  *)
(* ------------------------------------------------------------------------- *)

let LSKT_HAAR_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(G:Y group) (top:Y topology) (m0:Y measure_space) (f:Y->complex).
     haar_measure G top m0 /\ second_countable top /\
     continuous_map (top,euclidean) f /\
     (?s. compact_in top s /\
          !x. x IN topspace top /\ ~(x IN s) ==> f x = Cx(&0))
     ==> measure_integrable m0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:Y group`; `top:Y topology`; `m0:Y measure_space`;
    `\q:num. (f:Y->complex)`; `\x:Y. Cx(&1)`; `[0]`; `0`;
    `group_id (G:Y group)`] PI_MEASURE_TENSOR_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
                    IN_UNIV; GROUP_ID] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `s:Y->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; COMPLEX_MUL_RID;
              CONJUNCT1 pi_measure] THEN
  MP_TAC(ISPECL
   [`\a:Y. \j:num. if j = 0 then a else ARB`;
    `cartesian_product (0..0) (\j:num. measure_carrier (m0:Y measure_space))`;
    `m0:Y measure_space`; `\c:num->Y. (f:Y->complex) (c 0)`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0; LE] THEN
    SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[o_DEF; ETA_AX]);;

(* ========================================================================= *)
(* Part 1. The infinite places of a number field without real places and the *)
(* coordinates of its infinite adeles.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Places and their chosen embeddings.                                       *)
(* ------------------------------------------------------------------------- *)

let LSKT_REAL_PLACES_EMPTY = prove
 (`!k:A ring. real_infinite_places k = {} <=> real_embeddings k = {}`,
  REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY]);;

(* Every embedding is the chosen embedding of its place or the conjugate of  *)
(* it, and it is not its own conjugate.                                      *)

let LSKT_EMBEDDING_CASES = prove
 (`!(k:A ring) (e:A->complex).
     real_infinite_places k = {} /\ e IN complex_embeddings k
     ==> (\x. norm(e x)) IN infinite_places k /\
         (infinite_place_embedding k (\x. norm(e x)) = e \/
          e = RESTRICTION (ring_carrier k)
                (cnj o infinite_place_embedding k (\x. norm(e x)))) /\
         ~(RESTRICTION (ring_carrier k) (cnj o e) = e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LSKT_REAL_PLACES_EMPTY] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `e:A->complex` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `e:A->complex`]
      INFINITE_PLACE_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ];
    MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] REAL_EMBEDDINGS_CNJ) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY]]);;

(* The chosen embeddings of different places are different and not           *)
(* conjugate.                                                                *)

let LSKT_PLACE_EMBEDDING_INJ = prove
 (`!(k:A ring) w w'.
     w IN infinite_places k /\ w' IN infinite_places k /\
     (infinite_place_embedding k w = infinite_place_embedding k w' \/
      infinite_place_embedding k w =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w'))
     ==> w = w'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `w':A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w'`;
                 `infinite_place_embedding (k:A ring) w`]
    COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* The chosen embedding of a place of a field without real places is not     *)
(* the conjugate of the chosen embedding of any place.                       *)

let LSKT_PLACE_EMBEDDING_NOT_CNJ = prove
 (`!(k:A ring) w w'.
     real_infinite_places k = {} /\
     w IN infinite_places k /\ w' IN infinite_places k
     ==> ~(infinite_place_embedding k w =
           RESTRICTION (ring_carrier k)
             (cnj o infinite_place_embedding k w'))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `w:A->real = w'` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LSKT_PLACE_EMBEDDING_INJ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w'`]
    LSKT_EMBEDDING_CASES) THEN
  ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING] THEN ASM_MESON_TAC[]);;

(* An enumeration of the infinite places by 0..m.                            *)

let LSKT_PLACES_ENUM = prove
 (`!k:A ring.
     number_field k
     ==> ?m (pl:num->A->real).
           (!j. j IN 0..m ==> pl j IN infinite_places k) /\
           (!w. w IN infinite_places k ==> ?j. j IN 0..m /\ pl j = w) /\
           (!i j. i IN 0..m /\ j IN 0..m /\ pl i = pl j ==> i = j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_places (k:A ring)`;
                 `CARD(infinite_places (k:A ring))`] HAS_SIZE_INDEX) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_INFINITE_PLACES] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pl:num->A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(infinite_places (k:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(infinite_places (k:A ring)) - 1`; `pl:num->A->real`] THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `!j. j <= CARD(infinite_places (k:A ring)) - 1 <=>
        j < CARD(infinite_places k)`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The infinite adeles in coordinates: for an enumeration pl of the infinite *)
(* places by an index set ix, z |-> (z at the chosen embedding of pl j) is   *)
(* an isomorphism of topological rings onto the product of copies of C.      *)
(* ------------------------------------------------------------------------- *)

(* The index of a place.                                                     *)

let LSKT_IDX = prove
 (`!(k:A ring) (ix:J->bool) (pl:J->A->real).
     real_infinite_places k = {} /\
     (!j. j IN ix ==> pl j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j IN ix /\ pl j = w) /\
     (!i j. i IN ix /\ j IN ix /\ pl i = pl j ==> i = j)
     ==> (!e. e IN complex_embeddings k
              ==> (@j. j IN ix /\ pl j = (\x. norm(e x))) IN ix /\
                  pl (@j. j IN ix /\ pl j = (\x. norm(e x))) =
                  (\x. norm(e x))) /\
         (!j. j IN ix ==> (@i. i IN ix /\ pl i = pl j) = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] LSKT_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    CONV_TAC SELECT_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:J` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `i:J` THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* The function that reads a family d of complex numbers, indexed by the     *)
(* places, at an embedding (the value at the chosen embedding, its conjugate *)
(* at the other one) is compatible with conjugation.                         *)

let LSKT_COORD_INV_CNJ = prove
 (`!(k:A ring) (d:(A->real)->complex) (e:A->complex).
     real_infinite_places k = {} /\ e IN complex_embeddings k
     ==> (if infinite_place_embedding k
               (\x. norm(RESTRICTION (ring_carrier k) (cnj o e) x)) =
             RESTRICTION (ring_carrier k) (cnj o e)
          then d (\x. norm(RESTRICTION (ring_carrier k) (cnj o e) x))
          else cnj(d (\x. norm(RESTRICTION (ring_carrier k) (cnj o e) x)))) =
         cnj(if infinite_place_embedding k (\x. norm(e x)) = e
             then d (\x. norm(e x)) else cnj(d (\x. norm(e x))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_CONJUGATE_EMBEDDING] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] LSKT_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC))
  THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `infinite_place_embedding k (\x. norm((e:A->complex) x)) =
      RESTRICTION (ring_carrier k) (cnj o e) /\
      ~(infinite_place_embedding k (\x. norm(e x)) = e)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `\x. norm((e:A->complex) x)`]
        INFINITE_PLACE_EMBEDDING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `infinite_place_embedding k (\x. norm((e:A->complex) x))`]
       COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[CNJ_CNJ]]]);;

(* The two maps are mutually inverse continuous ring homomorphisms.          *)

let LSKT_COORD_RING = prove
 (`!(k:A ring) (ix:J->bool) (pl:J->A->real).
     real_infinite_places k = {} /\
     (!j. j IN ix ==> pl j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j IN ix /\ pl j = w) /\
     (!i j. i IN ix /\ j IN ix /\ pl i = pl j ==> i = j)
     ==> ring_homomorphism
           (infinite_adele_ring k,product_ring ix (\j. complex_ring))
           (\z. RESTRICTION ix
                  (\j. z (infinite_place_embedding k (pl j)))) /\
         ring_homomorphism
           (product_ring ix (\j. complex_ring),infinite_adele_ring k)
           (\c. RESTRICTION (complex_embeddings k)
                  (\e. if infinite_place_embedding k (\x. norm(e x)) = e
                       then c (@j. j IN ix /\ pl j = (\x. norm(e x)))
                       else cnj(c (@j. j IN ix /\
                                       pl j = (\x. norm(e x)))))) /\
         continuous_map
           (infinite_adele_topology k,product_topology ix (\j. euclidean))
           (\z. RESTRICTION ix
                  (\j. z (infinite_place_embedding k (pl j)))) /\
         continuous_map
           (product_topology ix (\j. euclidean),infinite_adele_topology k)
           (\c. RESTRICTION (complex_embeddings k)
                  (\e. if infinite_place_embedding k (\x. norm(e x)) = e
                       then c (@j. j IN ix /\ pl j = (\x. norm(e x)))
                       else cnj(c (@j. j IN ix /\
                                       pl j = (\x. norm(e x)))))) /\
         (!z. z IN ring_carrier(infinite_adele_ring k)
              ==> (\c. RESTRICTION (complex_embeddings k)
                     (\e. if infinite_place_embedding k (\x. norm(e x)) = e
                          then c (@j. j IN ix /\ pl j = (\x. norm(e x)))
                          else cnj(c (@j. j IN ix /\
                                          pl j = (\x. norm(e x))))))
                  ((\z. RESTRICTION ix
                          (\j. z (infinite_place_embedding k (pl j)))) z) =
                  z) /\
         (!c. c IN ring_carrier(product_ring ix (\j. complex_ring))
              ==> (\z. RESTRICTION ix
                         (\j. z (infinite_place_embedding k (pl j))))
                  ((\c. RESTRICTION (complex_embeddings k)
                     (\e. if infinite_place_embedding k (\x. norm(e x)) = e
                          then c (@j. j IN ix /\ pl j = (\x. norm(e x)))
                          else cnj(c (@j. j IN ix /\
                                          pl j = (\x. norm(e x)))))) c) =
                  c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_IDX) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `!j:J. j IN ix
          ==> infinite_place_embedding (k:A ring) (pl j) IN
              complex_embeddings k /\
              (\x. norm(infinite_place_embedding k (pl j) x)) = pl j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:J` THEN DISCH_TAC THEN
    MATCH_MP_TAC INFINITE_PLACE_EMBEDDING THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:J->complex.
      RESTRICTION (complex_embeddings (k:A ring))
        (\e. if infinite_place_embedding k (\x. norm(e x)) = e
             then c (@j. j IN ix /\ (pl:J->A->real) j = (\x. norm(e x)))
             else cnj(c (@j. j IN ix /\ pl j = (\x. norm(e x))))) IN
      ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\w:A->real. (c:J->complex) (@j. j IN ix /\ (pl:J->A->real) j = w)`;
      `e:A->complex`] LSKT_COORD_INV_CNJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:J` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PRODUCT_RING; CONJUNCT2 INFINITE_ADELE_RING;
                COMPLEX_RING_CLAUSES; RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CNJ_CX; CNJ_NEG; CNJ_ADD; CNJ_MUL];
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:J` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`\j:J. (euclidean:complex topology)`; `ix:J->bool`;
      `(@j:J. j IN ix /\ (pl:J->A->real) j = (\x. norm((e:A->complex) x)))`]
     CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `infinite_place_embedding k (\x. norm((e:A->complex) x)) = e` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                   IN_UNIV]) THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_CASES_TAC
     `infinite_place_embedding k (\x. norm((e:A->complex) x)) = e`
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] LSKT_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
    X_GEN_TAC `c:J->complex` THEN
    REWRITE_TAC[PRODUCT_RING; COMPLEX_RING_CLAUSES; IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `j:J` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* GL_N of the infinite adeles in coordinates: an isomorphism of topological *)
(* groups onto the product of copies of GL_N(C).                             *)
(* ------------------------------------------------------------------------- *)

let LSKT_COORD_GL = prove
 (`!(k:A ring) (ix:J->bool) (pl:J->A->real).
     real_infinite_places k = {} /\
     (!j. j IN ix ==> pl j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j IN ix /\ pl j = w) /\
     (!i j. i IN ix /\ j IN ix /\ pl i = pl j ==> i = j)
     ==> group_isomorphism
           (general_linear_group(infinite_adele_ring k),
            product_group ix (\j. general_linear_group complex_ring))
           (\x:((A->complex)->complex)^N^N.
              RESTRICTION ix
                (\j. ring_matrix_map
                       (\z. z (infinite_place_embedding k (pl j))) x)) /\
         homeomorphic_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),
            product_topology ix
              (\j. general_linear_topology complex_ring euclidean))
           (\x:((A->complex)->complex)^N^N.
              RESTRICTION ix
                (\j. ring_matrix_map
                       (\z. z (infinite_place_embedding k (pl j))) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LSKT_COORD_RING) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `product_ring (ix:J->bool) (\j. complex_ring)`;
    `infinite_adele_topology (k:A ring)`;
    `product_topology (ix:J->bool) (\j. (euclidean:complex topology))`;
    `\z:(A->complex)->complex.
        RESTRICTION (ix:J->bool)
          (\j. z (infinite_place_embedding (k:A ring) (pl j)))`;
    `\c:J->complex.
        RESTRICTION (complex_embeddings (k:A ring))
          (\e. if infinite_place_embedding k (\x. norm(e x)) = e
               then c (@j. j IN ix /\ (pl:J->A->real) j = (\x. norm(e x)))
               else cnj(c (@j. j IN ix /\ pl j = (\x. norm(e x)))))`]
   (INST_TYPE [`:N`,`:N`] GENERAL_LINEAR_GROUP_INVERSE_RING_MAPS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF;
                TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM)
   (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HOMEOMORPHIC_MAPS_MAP])) THEN
  SUBGOAL_THEN
   `(\x:((A->complex)->complex)^N^N.
       RESTRICTION (ix:J->bool)
         (\j. ring_matrix_map
                (\z. z (infinite_place_embedding (k:A ring) (pl j))) x)) =
    (\y:(J->complex)^N^N.
       RESTRICTION ix (\i. ring_matrix_map (\c. c i) y)) o
    ring_matrix_map
     (\z:(A->complex)->complex.
        RESTRICTION ix (\j. z (infinite_place_embedding k (pl j))))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:((A->complex)->complex)^N^N` THEN
    REWRITE_TAC[o_THM; RING_MATRIX_MAP_RING_MATRIX_MAP;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group (product_ring (ix:J->bool) (\j. complex_ring))
      :((J->complex)^N^N)group` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ix:J->bool`; `\j:J. complex_ring`]
     (INST_TYPE [`:N`,`:N`] GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING))
    THEN
    REWRITE_TAC[];
    MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (product_ring (ix:J->bool) (\j. complex_ring))
        (product_topology ix (\j. (euclidean:complex topology)))
      :((J->complex)^N^N)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ix:J->bool`; `\j:J. complex_ring`;
                   `\j:J. (euclidean:complex topology)`]
     (INST_TYPE [`:N`,`:N`] HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING)) THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES]]);;

(* The coordinates of GL2 of the infinite adeles of a number field without   *)
(* real places, along an enumeration of the places by 0..m.                  *)

let LSKT_COORD = prove
 (`!k:A ring.
     number_field k /\ real_infinite_places k = {}
     ==> ?m (pl:num->A->real).
           (!j. j IN 0..m ==> pl j IN infinite_places k) /\
           (!w. w IN infinite_places k ==> ?j. j IN 0..m /\ pl j = w) /\
           (!i j. i IN 0..m /\ j IN 0..m /\ pl i = pl j ==> i = j) /\
           group_isomorphism
             (general_linear_group(infinite_adele_ring k),
              product_group (0..m) (\j. general_linear_group complex_ring))
             (\x:((A->complex)->complex)^2^2.
                RESTRICTION (0..m)
                  (\j. ring_matrix_map
                         (\z. z (infinite_place_embedding k (pl j))) x)) /\
           homeomorphic_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),
              product_topology (0..m)
                (\j. general_linear_topology complex_ring euclidean))
             (\x:((A->complex)->complex)^2^2.
                RESTRICTION (0..m)
                  (\j. ring_matrix_map
                         (\z. z (infinite_place_embedding k (pl j))) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `pl:num->A->real` STRIP_ASSUME_TAC) o
   MATCH_MP LSKT_PLACES_ENUM) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `pl:num->A->real`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LSKT_COORD_GL THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 2. Pure tensors as archimedean test factors.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Smooth compactly supported functions on GL2(C) along the lines c + t b of *)
(* complex matrices (the chart real^8 of FLT/archgl2.ml is used in this      *)
(* section only).                                                            *)
(* ------------------------------------------------------------------------- *)

(* The coordinates in real^8 of a complex matrix, as a term.                 *)

let lskt_d8 =
  let tm = `vector[Re((m:complex^2^2)$1$1); Im(m$1$1); Re(m$1$2); Im(m$1$2);
                   Re(m$2$1); Im(m$2$1); Re(m$2$2); Im(m$2$2)]:real^8` in
  fun t -> vsubst [t,`m:complex^2^2`] tm;;

(* The chart is affine.                                                      *)

let LSKT_C8_LINE = prove
 (`!(p:real^8) (a:real^8) (t:real).
     (ring_mat2 (complex((p + t % a)$1,(p + t % a)$2))
                (complex((p + t % a)$3,(p + t % a)$4))
                (complex((p + t % a)$5,(p + t % a)$6))
                (complex((p + t % a)$7,(p + t % a)$8)):complex^2^2) =
     (lambda i j.
        (ring_mat2 (complex(p$1,p$2)) (complex(p$3,p$4))
                   (complex(p$5,p$6)) (complex(p$7,p$8)):complex^2^2)$i$j +
        Cx t *
        (ring_mat2 (complex(a$1,a$2)) (complex(a$3,a$4))
                   (complex(a$5,a$6)) (complex(a$7,a$8)):complex^2^2)$i$j)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
  SIMP_TAC[RING_MAT2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH;
           RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX] THEN
  REAL_ARITH_TAC);;

(* The derivative of a smooth compactly supported function along the lines   *)
(* in a fixed direction b is a smooth compactly supported function.          *)

let LSKT_GL2C_DIRECTIONAL = prove
 (`!(ph:complex^2^2->complex) (b:complex^2^2).
     smooth_compact_gl2c ph
     ==> ?ph'. smooth_compact_gl2c ph' /\
               !c:complex^2^2.
                 ((\t:real^1. ph((lambda i j. c$i$j + Cx(drop t) * b$i$j)
                                 :complex^2^2))
                  has_vector_derivative ph' c) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; lskt_d8 `b:complex^2^2`]
    CR_ADELIC_SMOOTH_COMPACT_GL2C_DIRECTIONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL
     [ACCEPT_TAC th; ALL_TAC]) THEN
  X_GEN_TAC `c:complex^2^2` THEN
  MP_TAC(ISPECL
   [`\p:real^8. (ph:complex^2^2->complex)
        (ring_mat2 (complex(p$1,p$2)) (complex(p$3,p$4))
                   (complex(p$5,p$6)) (complex(p$7,p$8)))`;
    lskt_d8 `c:complex^2^2`; lskt_d8 `b:complex^2^2`]
   CR_ADELIC_HAS_VECTOR_DERIVATIVE_LINE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[LSKT_C8_LINE; CR_ADELIC_C8_COORDS]);;

(* The invertible matrices are open along lines.                             *)

let LSKT_GL2C_OPEN_LINE = prove
 (`!(c:complex^2^2) (b:complex^2^2).
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> ?d. &0 < d /\
             !t. abs t < d
                 ==> ~(ring_matrix_det complex_ring
                         ((lambda i j. c$i$j + Cx t * b$i$j):complex^2^2) =
                       Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{x:real^8 | ~(ring_matrix_det complex_ring
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))
                     :complex^2^2) = Cx(&0))}`;
    lskt_d8 `c:complex^2^2`; lskt_d8 `b:complex^2^2`]
   CR_ADELIC_OPEN_LINE) THEN
  REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS; IN_ELIM_THM; LSKT_C8_LINE;
              CR_ADELIC_C8_COORDS] THEN
  ASM_REWRITE_TAC[]);;

(* Continuity and compact support in the topology of GL2(C).                 *)

let LSKT_GL2C_CONT_SUPPORT = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph
     ==> continuous_map
           (general_linear_topology complex_ring euclidean,euclidean) ph /\
         ?s. compact_in (general_linear_topology complex_ring euclidean) s /\
             !x. x IN topspace(general_linear_topology complex_ring
                                 euclidean) /\
                 ~(x IN s)
                 ==> ph x = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `general_linear_topology complex_ring euclidean closure_of
    {x:complex^2^2 | ~((ph:complex^2^2->complex) x = vec 0)}` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex^2^2` THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `{x:complex^2^2 | ~((ph:complex^2^2->complex) x = vec 0)}`]
   CLOSURE_OF_SUBSET_INTER) THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; COMPLEX_VEC_0] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lines x + t u of is_arch_test_factor in GL2 of the infinite adeles.   *)
(* ------------------------------------------------------------------------- *)

let LSKT_LINE_MATRIX = prove
 (`!(k:A ring) (x:((A->complex)->complex)^N^N)
    (u:((A->complex)->complex)^N^N) (t:real).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u
     ==> ring_matrix (infinite_adele_ring k)
           ((lambda i j. RESTRICTION (complex_embeddings k)
                           (\e. (x$i$j) e + Cx t * (u$i$j) e))
            :((A->complex)->complex)^N^N)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_ADD; CNJ_MUL; CNJ_CX]);;

(* The matrix of a point of the line at an embedding.                        *)

let LSKT_LINE_COMP = prove
 (`!(k:A ring) (x:((A->complex)->complex)^2^2)
    (u:((A->complex)->complex)^2^2) (t:real) (s:A->complex).
     s IN complex_embeddings k
     ==> ((lambda i j.
             (((lambda i j. RESTRICTION (complex_embeddings k)
                              (\e. (x$i$j) e + Cx t * (u$i$j) e))
               :((A->complex)->complex)^2^2)$i$j) s):complex^2^2) =
         (lambda i j. ((lambda i j. (x$i$j) s):complex^2^2)$i$j +
                      Cx t * ((lambda i j. (u$i$j) s):complex^2^2)$i$j)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RESTRICTION]);;

(* The line stays in the group for small t.                                  *)

let LSKT_LINE_IN_GL = prove
 (`!(k:A ring) (x:((A->complex)->complex)^2^2)
    (u:((A->complex)->complex)^2^2).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
     ==> ?d. &0 < d /\
             !t. abs t < d
                 ==> ((lambda i j. RESTRICTION (complex_embeddings k)
                                     (\e. (x$i$j) e + Cx t * (u$i$j) e))
                      :((A->complex)->complex)^2^2) IN
                     group_carrier
                      (general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]) THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (u:((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ring_matrix]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_embeddings (k:A ring)`;
    `\(s:A->complex) (t:real).
        ~(ring_matrix_det complex_ring
           (ring_matrix_map (\z:(A->complex)->complex. z s)
             ((lambda i j. RESTRICTION (complex_embeddings (k:A ring))
                (\e. ((x:((A->complex)->complex)^2^2)$i$j) e +
                     Cx t * ((u:((A->complex)->complex)^2^2)$i$j) e))
              :((A->complex)->complex)^2^2)) = Cx(&0))`]
   FINITE_COMMON_RADIUS) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
    ASM_SIMP_TAC[LSKT_LINE_COMP] THEN
    MATCH_MP_TAC LSKT_GL2C_OPEN_LINE THEN
    REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  ASM_SIMP_TAC[LSKT_LINE_MATRIX]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors in the coordinates: continuity and compact support.          *)
(* ------------------------------------------------------------------------- *)

(* A product over the places along an enumeration.                           *)

let LSKT_TENSOR_ENUM = prove
 (`!(k:A ring) m (pl:num->A->real) (h:(A->real)->complex).
     (!j. j IN 0..m ==> pl j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j IN 0..m /\ pl j = w) /\
     (!i j. i IN 0..m /\ j IN 0..m /\ pl i = pl j ==> i = j)
     ==> cproduct (infinite_places k) h = cproduct (0..m) (\j. h (pl j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `infinite_places (k:A ring) = IMAGE (pl:num->A->real) (0..m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pl:num->A->real`; `h:(A->real)->complex`; `0..m`] CPRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let LSKT_TENSOR_CONT_SUPPORT = prove
 (`!(k:A ring) (fs:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     (!w. w IN infinite_places k ==> smooth_compact_gl2c (fs w))
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (\x:((A->complex)->complex)^2^2.
                cproduct (infinite_places k)
                  (\w. fs w ((lambda i j. (x$i$j)
                                (infinite_place_embedding k w))
                             :complex^2^2))) /\
         ?c. compact_in
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) c /\
             !x:((A->complex)->complex)^2^2.
                 x IN group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                 ~(x IN c)
                 ==> cproduct (infinite_places k)
                       (\w. fs w ((lambda i j. (x$i$j)
                                     (infinite_place_embedding k w))
                                  :complex^2^2)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LSKT_COORD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `pl:num->A->real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `th = \x:((A->complex)->complex)^2^2.
            RESTRICTION (0..m)
              (\j. ring_matrix_map
                     (\z:(A->complex)->complex.
                        z (infinite_place_embedding (k:A ring) (pl j))) x)`
  THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)^2^2.
      cproduct (infinite_places (k:A ring))
        (\w. fs w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                   :complex^2^2)) =
      cproduct (0..m)
        (\j. (fs:(A->real)->complex^2^2->complex) (pl j)
               ((th:((A->complex)->complex)^2^2->num->complex^2^2) x j))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:num`; `pl:num->A->real`;
      `\w:A->real. (fs:(A->real)->complex^2^2->complex) w
          ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                        (infinite_place_embedding k w)):complex^2^2)`]
     LSKT_TENSOR_ENUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXPAND_TAC "th" THEN
    ASM_SIMP_TAC[RESTRICTION; INFINITE_ADELE_MATRIX_LAMBDA_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `\j:num. (fs:(A->real)->complex^2^2->complex) (pl j)`; `m:num`]
   CPRODUCT_TENSOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKT_GL2C_CONT_SUPPORT THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `sp:(num->complex^2^2)->bool` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)
       :(((A->complex)->complex)^2^2)topology`;
      `product_topology (0..m)
         (\j:num. general_linear_topology complex_ring euclidean
                  :(complex^2^2)topology)`;
      `euclidean:(complex)topology`;
      `th:((A->complex)->complex)^2^2->num->complex^2^2`;
      `\t:num->complex^2^2.
          cproduct (0..m)
            (\j. (fs:(A->real)->complex^2^2->complex) (pl j) (t j))`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP; o_DEF];
    MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)
       :(((A->complex)->complex)^2^2)topology`;
      `product_topology (0..m)
         (\j:num. general_linear_topology complex_ring euclidean
                  :(complex^2^2)topology)`;
      `th:((A->complex)->complex)^2^2->num->complex^2^2`;
      `\t:num->complex^2^2.
          cproduct (0..m)
            (\j. (fs:(A->real)->complex^2^2->complex) (pl j) (t j))`;
      `sp:(num->complex^2^2)->bool`]
     HOMEOMORPHIC_MAP_COMPACT_SUPPORT) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of a pure tensor along a line: a sum over the places of    *)
(* pure tensors (product rule).                                              *)
(* ------------------------------------------------------------------------- *)

(* A family of functions that contains the functions vanishing on a set and  *)
(* is closed under sums on the set is closed under finite sums.              *)

let LSKT_FAMILY_VSUM = prove
 (`!(d:(X->complex)->bool) (dom:X->bool).
     (!q. (!x. x IN dom ==> q x = Cx(&0)) ==> q IN d) /\
     (!q1 q2 q. q1 IN d /\ q2 IN d /\
                (!x. x IN dom ==> q x = q1 x + q2 x)
                ==> q IN d)
     ==> !(qs:V->X->complex) (s:V->bool).
            FINITE s
            ==> !q. (!v. v IN s ==> qs v IN d) /\
                    (!x. x IN dom ==> q x = vsum s (\v. qs v x))
                    ==> q IN d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v0:V`; `s:V->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `q:X->complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL
   [`(qs:V->X->complex) v0`;
    `\x:X. vsum s (\v:V. (qs:V->X->complex) v x)`]) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* A set with a given membership predicate.                                  *)

let LSKT_SET_OF_PREDICATE = prove
 (`!p:X->bool. ?d. !q. q IN d <=> p q`,
  GEN_TAC THEN EXISTS_TAC `{q:X | p q}` THEN REWRITE_TAC[IN_ELIM_THM]);;

(* Splitting a sum over 1..n1+n2.                                            *)

let LSKT_VSUM_SPLIT = prove
 (`!(h:num->real^N) n1 n2.
     vsum (1..n1 + n2) h = vsum (1..n1) h + vsum (1..n2) (\i. h (i + n1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:num->real^N`; `1`; `n1:num`; `n2:num`]
    VSUM_ADD_SPLIT) THEN
  REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o BINOP_CONV)
   [ADD_SYM] THEN
  REWRITE_TAC[VSUM_OFFSET]);;

(* The product rule for a pure tensor along the line with the matrices       *)
(* (x at the embedding of w) + t (u at the embedding of w).                  *)

let LSKT_TENSOR_DERIVATIVE = prove
 (`!(k:A ring) (fs:(A->real)->complex^2^2->complex)
    (u:((A->complex)->complex)^2^2).
     number_field k /\
     (!w. w IN infinite_places k ==> smooth_compact_gl2c (fs w))
     ==> ?gs. (!v w. v IN infinite_places k /\ w IN infinite_places k
                     ==> smooth_compact_gl2c (gs v w)) /\
              !x:((A->complex)->complex)^2^2.
                ((\t:real^1.
                    cproduct (infinite_places k)
                     (\w. fs w
                       ((lambda i j.
                           ((lambda i j. (x$i$j)
                               (infinite_place_embedding k w))
                            :complex^2^2)$i$j +
                           Cx(drop t) *
                           ((lambda i j. (u$i$j)
                               (infinite_place_embedding k w))
                            :complex^2^2)$i$j):complex^2^2)))
                 has_vector_derivative
                 vsum (infinite_places k)
                  (\v. cproduct (infinite_places k)
                        (\w. gs v w
                          ((lambda i j. (x$i$j)
                              (infinite_place_embedding k w))
                           :complex^2^2)))) (at (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places (k:A ring)
        ==> ?ph'. smooth_compact_gl2c ph' /\
                  !c:complex^2^2.
                    ((\t:real^1.
                        (fs:(A->real)->complex^2^2->complex) w
                         ((lambda i j. c$i$j +
                             Cx(drop t) *
                             ((lambda i j.
                                ((u:((A->complex)->complex)^2^2)$i$j)
                                (infinite_place_embedding k w))
                              :complex^2^2)$i$j):complex^2^2))
                     has_vector_derivative ph' c) (at (lift(&0)))`
   (X_CHOOSE_TAC `dq:(A->real)->complex^2^2->complex` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKT_GL2C_DIRECTIONAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(v:A->real) (w:A->real).
       if w = v then (dq:(A->real)->complex^2^2->complex) v else fs w` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  SUBGOAL_THEN
   `vsum (infinite_places (k:A ring))
     (\v. cproduct (infinite_places k)
           (\w. (if w = v then (dq:(A->real)->complex^2^2->complex) v
                 else fs w)
                ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                              (infinite_place_embedding k w))
                 :complex^2^2))) =
    vsum (infinite_places k)
     (\v. cproduct (infinite_places k)
           (\w. if w = v
                then dq v ((lambda i j. (x$i$j)
                             (infinite_place_embedding k v)):complex^2^2)
                else fs w ((lambda i j. (x$i$j)
                             (infinite_place_embedding k w)):complex^2^2)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_places (k:A ring)`;
    `\(w:A->real) (t:real^1).
        (fs:(A->real)->complex^2^2->complex) w
         ((lambda i j.
             ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                           (infinite_place_embedding k w))
              :complex^2^2)$i$j +
             Cx(drop t) *
             ((lambda i j. ((u:((A->complex)->complex)^2^2)$i$j)
                           (infinite_place_embedding k w))
              :complex^2^2)$i$j):complex^2^2)`;
    `\w:A->real.
        (dq:(A->real)->complex^2^2->complex) w
         ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                       (infinite_place_embedding (k:A ring) w))
          :complex^2^2)`;
    `lift(&0)`] HAS_VECTOR_DERIVATIVE_CPRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; LAMBDA_ETA]);;

(* The derivative along a line of a function that agrees on the group with  *)
(* a finite sum of pure tensors.                                             *)

let LSKT_TENSOR_SUM_DERIVATIVE = prove
 (`!(k:A ring) n (fam:num->(A->real)->complex^2^2->complex)
    (u:((A->complex)->complex)^2^2)
    (q:((A->complex)->complex)^2^2->complex).
     number_field k /\
     (!r w. r IN 1..n /\ w IN infinite_places k
            ==> smooth_compact_gl2c (fam r w)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q x = vsum (1..n)
                     (\r. cproduct (infinite_places k)
                           (\w. fam r w ((lambda i j. (x$i$j)
                                   (infinite_place_embedding k w))
                                 :complex^2^2)))) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
     ==> ?gg. (!r v w. r IN 1..n /\ v IN infinite_places k /\
                       w IN infinite_places k
                       ==> smooth_compact_gl2c (gg r v w)) /\
              !x:((A->complex)->complex)^2^2.
                  x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                  ==> ((\t:real^1.
                          q ((lambda i j.
                                RESTRICTION (complex_embeddings k)
                                  (\e. (x$i$j) e +
                                       Cx(drop t) * (u$i$j) e))
                             :((A->complex)->complex)^2^2))
                       has_vector_derivative
                       vsum (1..n)
                        (\r. vsum (infinite_places k)
                              (\v. cproduct (infinite_places k)
                                    (\w. gg r v w
                                      ((lambda i j. (x$i$j)
                                          (infinite_place_embedding k w))
                                       :complex^2^2)))))
                      (at (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. r IN 1..n
        ==> ?gs. (!v w. v IN infinite_places (k:A ring) /\
                        w IN infinite_places k
                        ==> smooth_compact_gl2c (gs v w)) /\
                 !x:((A->complex)->complex)^2^2.
                   ((\t:real^1.
                       cproduct (infinite_places k)
                        (\w. (fam:num->(A->real)->complex^2^2->complex) r w
                          ((lambda i j.
                              ((lambda i j. (x$i$j)
                                  (infinite_place_embedding k w))
                               :complex^2^2)$i$j +
                              Cx(drop t) *
                              ((lambda i j.
                                  ((u:((A->complex)->complex)^2^2)$i$j)
                                  (infinite_place_embedding k w))
                               :complex^2^2)$i$j):complex^2^2)))
                    has_vector_derivative
                    vsum (infinite_places k)
                     (\v. cproduct (infinite_places k)
                           (\w. gs v w
                             ((lambda i j. (x$i$j)
                                 (infinite_place_embedding k w))
                              :complex^2^2)))) (at (lift(&0)))`
   (X_CHOOSE_TAC `gg:num->(A->real)->(A->real)->complex^2^2->complex` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKT_TENSOR_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `gg:num->(A->real)->(A->real)->complex^2^2->complex` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:((A->complex)->complex)^2^2`;
    `u:((A->complex)->complex)^2^2`] LSKT_LINE_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\t:real^1.
        vsum (1..n)
         (\r. cproduct (infinite_places (k:A ring))
               (\w. (fam:num->(A->real)->complex^2^2->complex) r w
                 ((lambda i j.
                     ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                                   (infinite_place_embedding k w))
                      :complex^2^2)$i$j +
                     Cx(drop t) *
                     ((lambda i j. ((u:((A->complex)->complex)^2^2)$i$j)
                                   (infinite_place_embedding k w))
                      :complex^2^2)$i$j):complex^2^2)))`;
    `d0:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `drop(t:real^1)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LSKT_LINE_COMP THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A pure tensor of smooth compactly supported functions is an archimedean   *)
(* test factor. The family of is_arch_test_factor: the functions that agree  *)
(* on the group with a finite sum of such tensors.                           *)
(* ------------------------------------------------------------------------- *)

let LSKT_TENSOR_TEST_FACTOR = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     (!w. w IN infinite_places k ==> smooth_compact_gl2c (f w))
     ==> is_arch_test_factor k (cbd_arch_pure_tensor k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `f:(A->real)->complex^2^2->complex`]
      LSKT_TENSOR_CONT_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:((A->complex)->complex)^2^2->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[cbd_arch_pure_tensor]] THEN
  X_CHOOSE_THEN `d:(((A->complex)->complex)^2^2->complex)->bool`
   (LABEL_TAC "dmem")
   (BETA_RULE(ISPEC
     `\q:((A->complex)->complex)^2^2->complex.
         ?n (fam:num->(A->real)->complex^2^2->complex).
            (!r w. r IN 1..n /\ w IN infinite_places (k:A ring)
                   ==> smooth_compact_gl2c (fam r w)) /\
            !x. x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> q x = vsum (1..n)
                           (\r. cproduct (infinite_places k)
                                 (\w. fam r w
                                   ((lambda i j. (x$i$j)
                                       (infinite_place_embedding k w))
                                    :complex^2^2)))`
     LSKT_SET_OF_PREDICATE)) THEN
  SUBGOAL_THEN
   `!gs:(A->real)->complex^2^2->complex.
      (!w. w IN infinite_places (k:A ring) ==> smooth_compact_gl2c (gs w))
      ==> !q. (!x. x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                   ==> q x = cproduct (infinite_places k)
                              (\w. gs w ((lambda i j. (x$i$j)
                                           (infinite_place_embedding k w))
                                         :complex^2^2)))
              ==> q IN (d:(((A->complex)->complex)^2^2->complex)->bool)`
  (LABEL_TAC "tens") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `\r:num. (gs:(A->real)->complex^2^2->complex)`] THEN
    ASM_SIMP_TAC[VSUM_SING_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. (!x. x IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))
             ==> q x = Cx(&0))
        ==> q IN (d:(((A->complex)->complex)^2^2->complex)->bool)`
  (LABEL_TAC "zero") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `\r:num. (f:(A->real)->complex^2^2->complex)`] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q1 q2 q.
      q1 IN d /\ q2 IN d /\
      (!x. x IN group_carrier
                 (general_linear_group(infinite_adele_ring (k:A ring)))
           ==> q x = q1 x + q2 x)
      ==> q IN (d:(((A->complex)->complex)^2^2->complex)->bool)`
  (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `n1:num`
       (X_CHOOSE_THEN `fam1:num->(A->real)->complex^2^2->complex`
         STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `n2:num`
         (X_CHOOSE_THEN `fam2:num->(A->real)->complex^2^2->complex`
           STRIP_ASSUME_TAC))
       ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`n1 + n2:num`;
      `\(r:num) (w:A->real).
          if r <= n1
          then (fam1:num->(A->real)->complex^2^2->complex) r w
          else fam2 (r - n1) w`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN
      MATCH_MP_TAC(ARITH_RULE
       `1 <= r /\ r <= n1 + n2 /\ ~(r <= n1)
        ==> 1 <= r - n1 /\ r - n1 <= n2`) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LSKT_VSUM_SPLIT] THEN BINOP_TAC THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= r ==> ~(r + n1 <= n1)`; ADD_SUB]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`d:(((A->complex)->complex)^2^2->complex)->bool`;
    `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
     :((A->complex)->complex)^2^2->bool`]
   (INST_TYPE [`:num`,`:V`] LSKT_FAMILY_VSUM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fvn")] THEN
  MP_TAC(ISPECL
   [`d:(((A->complex)->complex)^2^2->complex)->bool`;
    `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
     :((A->complex)->complex)^2^2->bool`]
   (INST_TYPE [`:A->real`,`:V`] LSKT_FAMILY_VSUM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fvp")] THEN
  EXISTS_TAC `d:(((A->complex)->complex)^2^2->complex)->bool` THEN
  CONJ_TAC THENL
   [USE_THEN "tens" (MP_TAC o SPEC `f:(A->real)->complex^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[cbd_arch_pure_tensor];
    ALL_TAC] THEN
  X_GEN_TAC `q:((A->complex)->complex)^2^2->complex` THEN
  USE_THEN "dmem" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `fam:num->(A->real)->complex^2^2->complex`
     STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:((A->complex)->complex)^2^2.
         vsum (1..n)
          (\r. cproduct (infinite_places (k:A ring))
                (\w. (fam:num->(A->real)->complex^2^2->complex) r w
                  ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                   :complex^2^2)))` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(fam:num->(A->real)->complex^2^2->complex) r`]
     LSKT_TENSOR_CONT_SUPPORT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `fam:num->(A->real)->complex^2^2->complex`;
    `u:((A->complex)->complex)^2^2`;
    `q:((A->complex)->complex)^2^2->complex`]
   LSKT_TENSOR_SUM_DERIVATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `gg:num->(A->real)->(A->real)->complex^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hvd"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    USE_THEN "hvd" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE);
    ALL_TAC] THEN
  USE_THEN "fvn" (MP_TAC o SPECL
   [`\(r:num) (x:((A->complex)->complex)^2^2).
        vsum (infinite_places (k:A ring))
         (\v. cproduct (infinite_places k)
               (\w. (gg:num->(A->real)->(A->real)->complex^2^2->complex)
                      r v w
                      ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                       :complex^2^2)))`;
    `1..n`]) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    USE_THEN "fvp" (MP_TAC o SPECL
     [`\(v:A->real) (x:((A->complex)->complex)^2^2).
          cproduct (infinite_places (k:A ring))
           (\w. (gg:num->(A->real)->(A->real)->complex^2^2->complex)
                  r v w
                  ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                   :complex^2^2))`;
      `infinite_places (k:A ring)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "tens" (MP_TAC o SPEC
     `(gg:num->(A->real)->(A->real)->complex^2^2->complex) r v`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    USE_THEN "hvd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part 3. The K-type of a pure tensor, its invariance: LS_ARCH_TENSOR_SU2   *)
(* and LS_ARCH_TENSOR.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Matrices of GL2 of the infinite adeles at the chosen embeddings.          *)
(* ------------------------------------------------------------------------- *)

let LSKT_GL_RING_MATRIX = prove
 (`!(r:A ring) (x:A^N^N).
     x IN group_carrier(general_linear_group r) ==> ring_matrix r x`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

(* The matrix of a product at an embedding.                                  *)

let LSKT_COMP_MUL = prove
 (`!(k:A ring) (x:((A->complex)->complex)^2^2)
    (y:((A->complex)->complex)^2^2) (s:A->complex).
     s IN complex_embeddings k /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) y
     ==> ((lambda i j.
            ((ring_matrix_mul (infinite_adele_ring k) x y)$i$j) s)
          :complex^2^2) =
         ring_matrix_mul complex_ring
           ((lambda i j. (x$i$j) s):complex^2^2)
           ((lambda i j. (y$i$j) s):complex^2^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]);;

(* The matrix of the inclusion at a place w at the chosen embedding of a     *)
(* place w' (no real places).                                                *)

let LSKT_INCL_COMP = prove
 (`!(k:A ring) w w' (m:complex^2^2).
     real_infinite_places k = {} /\
     w IN infinite_places k /\ w' IN infinite_places k
     ==> ((lambda i j. ((arch_inf_gl_incl_at k w m)$i$j)
                       (infinite_place_embedding k w')):complex^2^2) =
         if w' = w then m else ring_matrix_1 complex_ring`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT; INFINITE_PLACE_EMBEDDING] THEN
  ASM_CASES_TAC `w':A->real = w` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(infinite_place_embedding k w' = infinite_place_embedding (k:A ring) w) /\
    ~(infinite_place_embedding k w' =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[LSKT_PLACE_EMBEDDING_INJ; LSKT_PLACE_EMBEDDING_NOT_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* Unitary matrices of determinant 1.                                        *)
(* ------------------------------------------------------------------------- *)

let LSKT_SU2_PARAM = prove
 (`!m:complex^2^2.
     complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1)
     ==> ?a b. norm a pow 2 + norm b pow 2 = &1 /\
               m = ring_mat2 a b (--(cnj b)) (cnj a)`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ROWS) THEN
  MAP_EVERY EXISTS_TAC [`a:complex`; `b:complex`] THEN
  ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
  UNDISCH_TAC `a * cnj c + b * cnj d = Cx(&0)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
  UNDISCH_TAC `a * cnj a + b * cnj b = Cx(&1)` THEN
  UNDISCH_TAC `a * d - b * c = Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

let LSKT_SU2_INVARIANT = prove
 (`!(ph:complex^2^2->complex) (m:complex^2^2) (x:complex^2^2).
     su2_bi_invariant ph /\ complex_row_isometry m /\
     ring_matrix_det complex_ring m = Cx(&1)
     ==> ph(ring_matrix_mul complex_ring x m) = ph x /\
         ph(ring_matrix_mul complex_ring m x) = ph x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:complex^2^2` LSKT_SU2_PARAM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`; `a:complex`; `b:complex`;
                  `x:complex^2^2`]
            (REWRITE_RULE[su2_bi_invariant] th)) THEN
    MP_TAC(SPECL [`a:complex`; `b:complex`; `Cx(&1)`; `Cx(&0)`;
                  `x:complex^2^2`]
            (REWRITE_RULE[su2_bi_invariant] th))) THEN
  ASM_REWRITE_TAC[CNJ_CX; COMPLEX_NEG_0; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  GSYM COMPLEX_RING_MATRIX_1_MAT2; CR_GL2C_MUL_LID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pure tensor of functions that are invariant under the unitary matrices  *)
(* of determinant 1 is invariant under the inclusions of these matrices at   *)
(* every place, on both sides.                                               *)
(* ------------------------------------------------------------------------- *)

let LSKT_TENSOR_INCL_INVARIANT = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex) w (m:complex^2^2)
    (y:((A->complex)->complex)^2^2).
     real_infinite_places k = {} /\
     (!v. v IN infinite_places k ==> su2_bi_invariant (f v)) /\
     w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k f
           (ring_matrix_mul (infinite_adele_ring k) y
              (arch_inf_gl_incl_at k w m)) =
         cbd_arch_pure_tensor k f y /\
         cbd_arch_pure_tensor k f
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w m) y) =
         cbd_arch_pure_tensor k f y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `complex_row_isometry (m:complex^2^2) /\
    ring_matrix_det complex_ring m = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (k:A ring) w` THEN
    SIMP_TAC[arch_row_isometry0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2) /\
    ring_matrix (infinite_adele_ring k)
      (arch_inf_gl_incl_at k w m:((A->complex)->complex)^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LSKT_GL_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2) (arch_inf_gl_incl_at k w m) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    ring_matrix_mul (infinite_adele_ring k)
      (arch_inf_gl_incl_at k w m) y IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_arch_pure_tensor] THEN CONJ_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `v:A->real`; `m:complex^2^2`]
    LSKT_INCL_COMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LSKT_COMP_MUL; INFINITE_PLACE_EMBEDDING] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CR_GL2C_MUL_LID] THEN
  MP_TAC(ISPECL
   [`(f:(A->real)->complex^2^2->complex) v`; `m:complex^2^2`;
    `(lambda i j. ((y:((A->complex)->complex)^2^2)$i$j)
                  (infinite_place_embedding (k:A ring) v)):complex^2^2`]
   LSKT_SU2_INVARIANT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trivial K-type: a function on GL2 of the infinite adeles that is 0    *)
(* off the group and right invariant under the inclusions of the unitary     *)
(* matrices of determinant 1 at every place is in the cut submodule of the   *)
(* trivial type.                                                             *)
(* ------------------------------------------------------------------------- *)

let LSKT_CUT_SUBMODULE_TRIVIAL = prove
 (`!(k:A ring) (h:((A->complex)->complex)^2^2->complex).
     (!x. ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
          ==> h x = Cx(&0)) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> h (ring_matrix_mul (infinite_adele_ring k) x
                       (arch_inf_gl_incl_at k w m)) = h x)
     ==> h IN arch_factor_cut_submodule k
               ((\w. 1),(\w i. 1,(\m r s. Cx(&1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`\j:num. (h:((A->complex)->complex)^2^2->complex)`;
    `\j:num. Cx(&1)`] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; ETA_AX; IN_NUMSEG] THEN
  ASM_SIMP_TAC[]);;

(* A pure tensor of functions invariant under the unitary matrices of        *)
(* determinant 1 is bi-finite of the trivial type (the type of               *)
(* cbd_weight_type k (&0) over a field without real places).                 *)

let LSKT_TENSOR_BI_FINITE = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex).
     real_infinite_places k = {} /\
     (!w. w IN infinite_places k ==> su2_bi_invariant (f w))
     ==> is_arch_factor_bi_finite k
           (arch_type_of_char (cbd_weight_type k (&0)))
           (cbd_arch_pure_tensor k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_rep_dual;
              cbd_weight_type] THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN CONJ_TAC THEN
  MATCH_MP_TAC LSKT_CUT_SUBMODULE_TRIVIAL THEN REWRITE_TAC[] THENL
   [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`w:A->real`; `m:complex^2^2`; `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
      ARCH_INF_GL_INCL_AT_IN_GL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring))
       :(((A->complex)->complex)^2^2)group`;
      `x:((A->complex)->complex)^2^2`;
      `arch_inf_gl_incl_at (k:A ring) w m:((A->complex)->complex)^2^2`]
     GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring))
       :(((A->complex)->complex)^2^2)group`;
      `x:((A->complex)->complex)^2^2`;
      `arch_inf_gl_incl_at (k:A ring) w m:((A->complex)->complex)^2^2`]
     GROUP_INV_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_GROUP_INV] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:(A->real)->complex^2^2->complex`; `w:A->real`;
      `ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)`;
      `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
         (x:((A->complex)->complex)^2^2)`]
     LSKT_TENSOR_INCL_INVARIANT) THEN
    ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_ADJUGATE; GROUP_INV];
    CONJ_TAC THENL [SIMP_TAC[cbd_arch_pure_tensor]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`w:A->real`; `m:complex^2^2`; `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:(A->real)->complex^2^2->complex`; `w:A->real`;
      `m:complex^2^2`; `x:((A->complex)->complex)^2^2`]
     LSKT_TENSOR_INCL_INVARIANT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* LS_ARCH_TENSOR_SU2: the pure tensor of smooth compactly supported         *)
(* functions invariant under the unitary matrices of determinant 1 is in the *)
(* algebra cbd_arch_algebra k (cbd_ktypes k).                                *)
(* ------------------------------------------------------------------------- *)

let LS_ARCH_TENSOR_SU2 = prove
 (`!(k:A ring) f.
     number_field k /\ real_infinite_places k = {} /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (f w) /\ su2_bi_invariant (f w))
     ==> cbd_arch_pure_tensor k f IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`1`;
    `\j:num. cbd_arch_pure_tensor (k:A ring)
               (f:(A->real)->complex^2^2->complex)`] THEN
  REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`; SING_GSPEC; VSUM_SING;
              ETA_AX] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(K ALL_TAC) THEN
  EXISTS_TAC `cbd_weight_type (k:A ring) (&0)` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[IN_INSERT];
    MATCH_MP_TAC LSKT_TENSOR_TEST_FACTOR THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC LSKT_TENSOR_BI_FINITE THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bi-invariance of a pure tensor of functions invariant under U(2) on both  *)
(* sides, and LS_ARCH_TENSOR.                                                *)
(* ------------------------------------------------------------------------- *)

let LSKT_TENSOR_BI_INVARIANT = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex).
     (!w. w IN infinite_places k ==> cbd_real_u2_bi_invariant (f w))
     ==> arch_bi_invariant k (cbd_arch_pure_tensor k f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((A->complex)->complex)^2^2`; `m1:((A->complex)->complex)^2^2`;
    `m2:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (ring_matrix_mul (infinite_adele_ring k)
         (m1:((A->complex)->complex)^2^2)
         (y:((A->complex)->complex)^2^2))
      (m2:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_arch_pure_tensor] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LSKT_COMP_MUL; INFINITE_PLACE_EMBEDDING; RING_MATRIX_MUL;
               LSKT_GL_RING_MATRIX] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN
  ASM_REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING]);;

let LS_ARCH_TENSOR = prove
 (`!(k:A ring) f.
     number_field k /\ real_infinite_places k = {} /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (f w) /\ cbd_real_u2_bi_invariant (f w))
     ==> cbd_arch_pure_tensor k f IN cbd_arch_algebra k (cbd_ktypes k) /\
         arch_bi_invariant k (cbd_arch_pure_tensor k f)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LS_ARCH_TENSOR_SU2 THEN
    ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT];
    MATCH_MP_TAC LSKT_TENSOR_BI_INVARIANT THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Part 4. The transport by an automorphism: LS_ARCH_TRANSPORT_CUTOFF and    *)
(* LS_TRANSPORT_ACCEPTED (any number field l).                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The transport of the infinite adeles by an element of the Galois group    *)
(* and by its inverse: mutually inverse continuous ring homomorphisms.       *)
(* ------------------------------------------------------------------------- *)

let LSKT_TRANSPORT_RING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     sg IN group_carrier(galois_group (k,l) h)
     ==> ring_homomorphism (l,l) sg /\
         ring_homomorphism (l,l) (inverse sg) /\
         (!x. inverse sg (sg x) = x) /\
         (!x. sg (inverse sg x) = x) /\
         ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
           (infinite_adele_transport (l,l) sg) /\
         ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
           (infinite_adele_transport (l,l) (inverse sg)) /\
         continuous_map (infinite_adele_topology l,infinite_adele_topology l)
           (infinite_adele_transport (l,l) sg) /\
         continuous_map (infinite_adele_topology l,infinite_adele_topology l)
           (infinite_adele_transport (l,l) (inverse sg)) /\
         (!z. z IN ring_carrier(infinite_adele_ring l)
              ==> infinite_adele_transport (l,l) (inverse sg)
                    (infinite_adele_transport (l,l) sg z) = z) /\
         (!z. z IN ring_carrier(infinite_adele_ring l)
              ==> infinite_adele_transport (l,l) sg
                    (infinite_adele_transport (l,l) (inverse sg) z) = z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\
    ring_homomorphism (l,l) (inverse sg)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. inverse sg (sg x) = x) /\ (!x:B. sg (inverse sg x) = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse (sg:B->B) o sg = (I:B->B) /\ sg o inverse sg = (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
               CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT] THEN
  CONJ_TAC THEN X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPOSE;
               INFINITE_ADELE_TRANSPORT_I]);;

(* The matrix maps on GL_N of the infinite adeles.                           *)

let LSKT_TRANSPORT_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     sg IN group_carrier(galois_group (k,l) h)
     ==> group_isomorphisms
           (general_linear_group(infinite_adele_ring l)
            :(((B->complex)->complex)^N^N)group,
            general_linear_group(infinite_adele_ring l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg),
            ring_matrix_map (infinite_adele_transport (l,l) (inverse sg))) /\
         homeomorphic_maps
           (general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l)
            :(((B->complex)->complex)^N^N)topology,
            general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg),
            ring_matrix_map (infinite_adele_transport (l,l) (inverse sg)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_INVERSE_RING_MAPS THEN
  ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY]);;

let LSKT_TRANSPORT_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     sg IN group_carrier(galois_group (k,l) h)
     ==> (!x:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) sg) x IN
                group_carrier(general_linear_group(infinite_adele_ring l))) /\
         (!x:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map
                  (infinite_adele_transport (l,l) (inverse sg)) x IN
                group_carrier(general_linear_group(infinite_adele_ring l))) /\
         (!x:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) (inverse sg))
                  (ring_matrix_map (infinite_adele_transport (l,l) sg) x) =
                x) /\
         (!x:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) sg)
                  (ring_matrix_map
                     (infinite_adele_transport (l,l) (inverse sg)) x) =
                x) /\
         (!x y:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
            y IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) sg)
                  (ring_matrix_mul (infinite_adele_ring l) x y) =
                ring_matrix_mul (infinite_adele_ring l)
                  (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
                  (ring_matrix_map (infinite_adele_transport (l,l) sg) y)) /\
         (!x:((B->complex)->complex)^N^N.
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            ==> ring_matrix_map (infinite_adele_transport (l,l) sg)
                  (group_inv (general_linear_group(infinite_adele_ring l))
                     x) =
                group_inv (general_linear_group(infinite_adele_ring l))
                  (ring_matrix_map (infinite_adele_transport (l,l) sg) x)) /\
         continuous_map
           (general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l)
            :(((B->complex)->complex)^N^N)topology,
            general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l))
           (ring_matrix_map (infinite_adele_transport (l,l) sg)) /\
         continuous_map
           (general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l)
            :(((B->complex)->complex)^N^N)topology,
            general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l))
           (ring_matrix_map (infinite_adele_transport (l,l) (inverse sg)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INST_TYPE [`:N`,`:N`] LSKT_TRANSPORT_GL)) THEN
  REWRITE_TAC[group_isomorphisms; homeomorphic_maps; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transport of an archimedean test factor, cut off outside the group,   *)
(* is an archimedean test factor.                                            *)
(* ------------------------------------------------------------------------- *)

(* All entries of a matrix, also at indices out of range.                    *)

let LSKT_ALL_ENTRIES = prove
 (`!(s:X->bool) (m:X^N^M).
     (!i j. m$i$j IN s) <=>
     (!i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
            ==> m$i$j IN s)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  MP_TAC(ISPEC `i:num`
   (INST_TYPE [`:M`,`:N`; `:X^N`,`:A`] FINITE_INDEX_INRANGE)) THEN
  MP_TAC(ISPEC `j:num`
   (INST_TYPE [`:N`,`:N`; `:X`,`:A`] FINITE_INDEX_INRANGE)) THEN
  ASM_MESON_TAC[]);;

(* The transport of a line is the line of the transports.                    *)

let LSKT_TRANSPORT_LINE = prove
 (`!(l:B ring) (sg:B->B) (x:((B->complex)->complex)^N^N)
    (u:((B->complex)->complex)^N^N) (t:real).
     ring_homomorphism (l,l) sg
     ==> ring_matrix_map (infinite_adele_transport (l,l) sg)
           ((lambda i j. RESTRICTION (complex_embeddings l)
                           (\e. (x$i$j) e + Cx t * (u$i$j) e))
            :((B->complex)->complex)^N^N) =
         (lambda i j.
            RESTRICTION (complex_embeddings l)
              (\e. ((ring_matrix_map (infinite_adele_transport (l,l) sg) x)
                    $i$j) e +
                   Cx t *
                   ((ring_matrix_map (infinite_adele_transport (l,l) sg) u)
                    $i$j) e))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_COMPOSE]);;

let LSKT_TRANSPORT_TEST_FACTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (fa:((B->complex)->complex)^2^2->complex).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     is_arch_test_factor l fa
     ==> is_arch_test_factor l
          (\x. if x IN group_carrier
                        (general_linear_group(infinite_adele_ring l))
               then fa (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
               else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:2`,`:N`] LSKT_TRANSPORT_FACTS)) THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d0:(((B->complex)->complex)^2^2->complex)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0")))
   (X_CHOOSE_THEN `c0:((B->complex)->complex)^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC
     `IMAGE (ring_matrix_map (infinite_adele_transport (l:B ring,l)
                                (inverse sg))
             :((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
            c0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC
       `general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology l)
        :(((B->complex)->complex)^2^2)topology` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_matrix_map (infinite_adele_transport (l:B ring,l) sg)
          (x:((B->complex)->complex)^2^2):((B->complex)->complex)^2^2` THEN
      ASM_SIMP_TAC[]]] THEN
  EXISTS_TAC
   `{q':((B->complex)->complex)^2^2->complex |
     ?q. q IN d0 /\
         !x. x IN group_carrier
                   (general_linear_group(infinite_adele_ring (l:B ring)))
             ==> q' x =
                 q (ring_matrix_map (infinite_adele_transport (l,l) sg) x)}`
  THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `fa:((B->complex)->complex)^2^2->complex` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q':((B->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
   STRIP_ASSUME_TAC) THEN
  USE_THEN "d0" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dq")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(q:((B->complex)->complex)^2^2->complex) o
      (ring_matrix_map (infinite_adele_transport (l:B ring,l) sg)
       :((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (l:B ring))
        (infinite_adele_topology l)
      :(((B->complex)->complex)^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  USE_THEN "dq" (MP_TAC o SPEC
   `ring_matrix_map (infinite_adele_transport (l:B ring,l) sg)
      (u:((B->complex)->complex)^2^2):((B->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LSKT_ALL_ENTRIES] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `infinite_adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "diff") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:((B->complex)->complex)^2^2.
        x IN group_carrier
              (general_linear_group(infinite_adele_ring (l:B ring)))
        ==> ((\t:real^1.
               (q':((B->complex)->complex)^2^2->complex)
                ((lambda i j. RESTRICTION (complex_embeddings l)
                                (\e. (x$i$j) e +
                                     Cx(drop t) *
                                     ((u:((B->complex)->complex)^2^2)$i$j)
                                     e))
                 :((B->complex)->complex)^2^2))
             has_vector_derivative
             vector_derivative
              (\t:real^1.
                 (q:((B->complex)->complex)^2^2->complex)
                  ((lambda i j. RESTRICTION (complex_embeddings l)
                     (\e. ((ring_matrix_map
                             (infinite_adele_transport (l,l) sg) x)$i$j) e +
                          Cx(drop t) *
                          ((ring_matrix_map
                             (infinite_adele_transport (l,l) sg) u)$i$j) e))
                   :((B->complex)->complex)^2^2))
              (at (lift(&0)))) (at (lift(&0)))`
  (LABEL_TAC "hv") THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] LSKT_LINE_IN_GL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1.
         (q:((B->complex)->complex)^2^2->complex)
          ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
             (\e. ((ring_matrix_map
                     (infinite_adele_transport (l,l) sg)
                     (x:((B->complex)->complex)^2^2))$i$j) e +
                  Cx(drop t) *
                  ((ring_matrix_map
                     (infinite_adele_transport (l,l) sg)
                     (u:((B->complex)->complex)^2^2))$i$j) e))
           :((B->complex)->complex)^2^2)`;
      `d1:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `drop(t:real^1)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LSKT_TRANSPORT_LINE];
      REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
      USE_THEN "diff" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    USE_THEN "hv" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE);
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:((B->complex)->complex)^2^2.
       vector_derivative
        (\t:real^1.
           (q:((B->complex)->complex)^2^2->complex)
            ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
               (\e. (y$i$j) e +
                    Cx(drop t) *
                    ((ring_matrix_map
                       (infinite_adele_transport (l,l) sg)
                       (u:((B->complex)->complex)^2^2))$i$j) e))
             :((B->complex)->complex)^2^2))
        (at (lift(&0)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  USE_THEN "hv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The embeddings under an automorphism; conjugate matrices.                 *)
(* ------------------------------------------------------------------------- *)

let LSKT_EMBEDDING_SHIFT = prove
 (`!(l:B ring) (f:B->B) (f':B->B) (e:B->complex).
     ring_homomorphism (l,l) f /\ (!x. f'(f x) = x) /\
     e IN complex_embeddings l
     ==> RESTRICTION (ring_carrier l) (e o f) IN complex_embeddings l /\
         RESTRICTION (ring_carrier l)
           (RESTRICTION (ring_carrier l) (e o f') o f) = e /\
         RESTRICTION (ring_carrier l)
           (RESTRICTION (ring_carrier l) (cnj o e) o f) =
         RESTRICTION (ring_carrier l)
           (cnj o RESTRICTION (ring_carrier l) (e o f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h")
   (CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "e"))) THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier l ==> f x IN ring_carrier l`
  (LABEL_TAC "c") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [USE_THEN "e" MP_TAC THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM; IN];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "c" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_REWRITE_TAC[o_THM; RESTRICTION]];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[o_THM; RESTRICTION]]);;

let LSKT_CNJ_MATRIX = prove
 (`!m:complex^2^2.
     ((lambda i j. cnj(m$i$j)):complex^2^2) =
     ring_mat2 (cnj(m$1$1)) (cnj(m$1$2)) (cnj(m$2$1)) (cnj(m$2$2))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  SIMP_TAC[RING_MAT2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let LSKT_SU2_CNJ = prove
 (`!m:complex^2^2.
     complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1)
     ==> complex_row_isometry ((lambda i j. cnj(m$i$j)):complex^2^2) /\
         ring_matrix_det complex_ring
           ((lambda i j. cnj(m$i$j)):complex^2^2) = Cx(&1)`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CR_ADELIC_COMPLEX_ROW_ISOMETRY_CNJ] THEN
  REWRITE_TAC[LSKT_CNJ_MATRIX; COMPLEX_RING_MATRIX_DET_MAT2;
              GSYM CNJ_MUL; GSYM CNJ_SUB] THEN
  UNDISCH_TAC `ring_matrix_det complex_ring (m:complex^2^2) = Cx(&1)` THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_CX]);;

(* The conjugate of the conjugate matrix.                                    *)

let LSKT_CNJ_CNJ_MATRIX = prove
 (`!m:complex^2^2.
     ((lambda i j. cnj(((lambda i j. cnj(m$i$j)):complex^2^2)$i$j))
      :complex^2^2) = m`,
  GEN_TAC THEN GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; CNJ_CNJ]);;

(* The embeddings that an automorphism f (inverse f') carries to a given     *)
(* embedding e or to its conjugate.                                          *)

let LSKT_SHIFT_EQ = prove
 (`!(l:B ring) (f:B->B) (f':B->B) (e:B->complex) (s:B->complex).
     ring_homomorphism (l,l) f /\ ring_homomorphism (l,l) f' /\
     (!x. f'(f x) = x) /\ (!x. f(f' x) = x) /\
     e IN complex_embeddings l /\ s IN complex_embeddings l
     ==> (RESTRICTION (ring_carrier l) (s o f) = e <=>
          s = RESTRICTION (ring_carrier l) (e o f')) /\
         (RESTRICTION (ring_carrier l) (s o f) =
          RESTRICTION (ring_carrier l) (cnj o e) <=>
          s = RESTRICTION (ring_carrier l)
                (cnj o RESTRICTION (ring_carrier l) (e o f')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B->B`; `f':B->B`; `e:B->complex`]
    LSKT_EMBEDDING_SHIFT) THEN
  MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `f:B->B`; `e:B->complex`]
    LSKT_EMBEDDING_SHIFT) THEN
  MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `f:B->B`; `s:B->complex`]
    LSKT_EMBEDDING_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "s2" o el 1 o CONJUNCTS) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "e3" (el 2 (CONJUNCTS th))) THEN
  DISCH_THEN(LABEL_TAC "e2" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `f:B->B`; `f':B->B`;
    `RESTRICTION (ring_carrier (l:B ring)) ((e:B->complex) o (f':B->B))`]
   LSKT_EMBEDDING_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "E3" o last o CONJUNCTS) THEN
  CONJ_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "s2" (ACCEPT_TAC o SYM);
    DISCH_THEN SUBST1_TAC THEN USE_THEN "e2" ACCEPT_TAC;
    DISCH_TAC THEN USE_THEN "s2" (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
    USE_THEN "e3" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN USE_THEN "E3" ACCEPT_TAC]);;

(* The transport of the inclusion at a place w is the inclusion at another   *)
(* place w' of the same kind, of the same matrix or (at a complex place) of  *)
(* its conjugate.                                                            *)

let LSKT_TRANSPORT_INCL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg w.
     sg IN group_carrier(galois_group (k,l) h) /\ w IN infinite_places l
     ==> ?w'. w' IN infinite_places l /\
              (w' IN real_infinite_places l <=>
               w IN real_infinite_places l) /\
              !m. m IN arch_row_isometry0 l w
                  ==> ?m'. m' IN arch_row_isometry0 l w' /\
                           (m' = m \/
                            ~(w IN real_infinite_places l) /\
                            m' = (lambda i j. cnj(m$i$j))) /\
                           ring_matrix_map
                             (infinite_adele_transport (l,l) sg)
                             (arch_inf_gl_incl_at l w m) =
                           arch_inf_gl_incl_at l w' m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ew = infinite_place_embedding (l:B ring) w` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `inverse (sg:B->B)`; `sg:B->B`; `ew:B->complex`]
   LSKT_EMBEDDING_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g0 = RESTRICTION (ring_carrier (l:B ring))
           ((ew:B->complex) o inverse (sg:B->B))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (l:B ring)
        ==> (RESTRICTION (ring_carrier l) (s o (sg:B->B)) = ew <=>
             s = g0) /\
            (RESTRICTION (ring_carrier l) (s o sg) =
             RESTRICTION (ring_carrier l) (cnj o ew) <=>
             s = RESTRICTION (ring_carrier l) (cnj o g0))`
  (LABEL_TAC "sh") THENL
   [X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `sg:B->B`; `inverse (sg:B->B)`; `ew:B->complex`;
      `s:B->complex`] LSKT_SHIFT_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:B->complex) IN real_embeddings l <=>
    ew IN real_embeddings (l:B ring)`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `l:B ring`; `sg:B->B`; `g0:B->complex`]
       REAL_EMBEDDINGS_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sh" (MP_TAC o SPEC `g0:B->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL
       [`l:B ring`; `l:B ring`; `inverse (sg:B->B)`; `ew:B->complex`]
       REAL_EMBEDDINGS_COMPOSE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm((g0:B->complex) x)) IN infinite_places (l:B ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g0:B->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm((g0:B->complex) x)) IN real_infinite_places l <=>
    w IN real_infinite_places (l:B ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`]
      IN_REAL_INFINITE_PLACES_NORM) THEN
    MP_TAC(ISPECL [`l:B ring`; `ew:B->complex`]
      IN_REAL_INFINITE_PLACES_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\x:B. norm((g0:B->complex) x)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ew' = infinite_place_embedding (l:B ring)
            (\x. norm((g0:B->complex) x))` THEN
  DISCH_TAC THEN X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((w:B->real) IN real_infinite_places l
     ==> !i j. real((m:complex^2^2)$i$j)) /\
    complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (l:B ring) w` THEN
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m':complex^2^2.
      m' IN arch_row_isometry0 (l:B ring) (\x. norm((g0:B->complex) x)) /\
      (m' = m \/
       ~(w IN real_infinite_places l) /\ m' = (lambda i j. cnj(m$i$j))) /\
      !s. s IN complex_embeddings l
          ==> (if s = g0 then m
               else if s = RESTRICTION (ring_carrier l) (cnj o g0)
               then ((lambda i j. cnj(m$i$j)):complex^2^2)
               else ring_matrix_1 complex_ring) =
              (if s = ew' then m'
               else if s = RESTRICTION (ring_carrier l) (cnj o ew')
               then ((lambda i j. cnj(m'$i$j)):complex^2^2)
               else ring_matrix_1 complex_ring)`
  MP_TAC THENL
   [ASM_CASES_TAC `ew':B->complex = g0` THENL
     [EXISTS_TAC `m:complex^2^2` THEN
      ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ew':B->complex = RESTRICTION (ring_carrier l) (cnj o g0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ew':B->complex = g0 \/
        ew' = RESTRICTION (ring_carrier l) (cnj o g0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier l) (cnj o (g0:B->complex)) = g0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~(ew':B->complex = g0)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((w:B->real) IN real_infinite_places l)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `ew:B->complex`]
        IN_REAL_INFINITE_PLACES_NORM) THEN
      MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`] REAL_EMBEDDINGS_CNJ) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(lambda i j. cnj((m:complex^2^2)$i$j)):complex^2^2` THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LSKT_SU2_CNJ; LSKT_CNJ_CNJ_MATRIX;
                 COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
    X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `s:B->complex = g0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m':complex^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (l:B ring) w (m:complex^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l)) /\
    arch_inf_gl_incl_at l (\x. norm((g0:B->complex) x)) (m':complex^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ARCH_INF_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `l:B ring` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `infinite_adele_ring (l:B ring)` THEN
    ASM_SIMP_TAC[LSKT_GL_RING_MATRIX] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `infinite_adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LSKT_GL_RING_MATRIX];
    X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_RING_MATRIX_MAP] THEN
    ASM_SIMP_TAC[infinite_adele_transport; RESTRICTION] THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT; COMPLEX_EMBEDDINGS_COMPOSE]
    THEN USE_THEN "cmp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transport and the K-types: the cut submodule of a family of           *)
(* characters ch that does not depend on the place within a kind and is      *)
(* trivial at the complex places is stable under the transport.              *)
(* ------------------------------------------------------------------------- *)

let LSKT_SPAN_SPAN = prove
 (`!s:(X->complex)->bool.
     complex_function_span (complex_function_span s) =
     complex_function_span s`,
  GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[COMPLEX_FUNCTION_SPAN_SUPERSET] THEN
  REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN; SUBSET_REFL;
              COMPLEX_FUNCTION_SPAN_SUPERSET]);;

(* The transport of a generator of the type submodule at w' is a generator   *)
(* at w.                                                                     *)

let LSKT_TRANSPORT_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (ch:(B->real)->complex^2^2->complex) w w'
    (t:num->((B->complex)->complex)^2^2->complex) (c0:num->complex)
    (q:((B->complex)->complex)^2^2->complex).
     sg IN group_carrier(galois_group (k,l) h) /\
     w IN infinite_places l /\
     (!m. m IN arch_row_isometry0 l w
          ==> ?m'. m' IN arch_row_isometry0 l w' /\
                   ch w' m' = ch w m /\
                   ring_matrix_map (infinite_adele_transport (l,l) sg)
                     (arch_inf_gl_incl_at l w m) =
                   arch_inf_gl_incl_at l w' m') /\
     (!j x. j IN 1..1 /\
            ~(x IN group_carrier
                    (general_linear_group(infinite_adele_ring l)))
            ==> t j x = Cx(&0)) /\
     (!j m x. j IN 1..1 /\ m IN arch_row_isometry0 l w' /\
              x IN group_carrier
                    (general_linear_group(infinite_adele_ring l))
              ==> t j (ring_matrix_mul (infinite_adele_ring l) x
                         (arch_inf_gl_incl_at l w' m)) =
                  vsum (1..1) (\i. ch w' m * t i x)) /\
     q = (\x. vsum (1..1) (\j. c0 j * t j x))
     ==> (!j x. j IN 1..1 /\
                ~(x IN group_carrier
                        (general_linear_group(infinite_adele_ring l)))
                ==> (\j x. if x IN group_carrier
                                     (general_linear_group
                                        (infinite_adele_ring l))
                           then t j (ring_matrix_map
                                       (infinite_adele_transport (l,l) sg) x)
                           else Cx(&0)) j x = Cx(&0)) /\
         (!j m x. j IN 1..1 /\ m IN arch_row_isometry0 l w /\
                  x IN group_carrier
                        (general_linear_group(infinite_adele_ring l))
                  ==> (\j x. if x IN group_carrier
                                       (general_linear_group
                                          (infinite_adele_ring l))
                             then t j (ring_matrix_map
                                         (infinite_adele_transport (l,l) sg)
                                         x)
                             else Cx(&0)) j
                        (ring_matrix_mul (infinite_adele_ring l) x
                           (arch_inf_gl_incl_at l w m)) =
                      vsum (1..1)
                       (\i. ch w m *
                            (\j x. if x IN group_carrier
                                             (general_linear_group
                                                (infinite_adele_ring l))
                                   then t j (ring_matrix_map
                                               (infinite_adele_transport
                                                  (l,l) sg) x)
                                   else Cx(&0)) i x)) /\
         (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then q (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
              else Cx(&0)) =
         (\x. vsum (1..1)
               (\j. c0 j *
                    (\j x. if x IN group_carrier
                                     (general_linear_group
                                        (infinite_adele_ring l))
                           then t j (ring_matrix_map
                                       (infinite_adele_transport (l,l) sg) x)
                           else Cx(&0)) j x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:2`,`:N`] LSKT_TRANSPORT_FACTS)) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`j:num`; `m:complex^2^2`; `x:((B->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->real`; `m:complex^2^2`]
      ARCH_INF_GL_INCL_AT_IN_GL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (infinite_adele_ring (l:B ring))
        (x:((B->complex)->complex)^2^2) (arch_inf_gl_incl_at l w m) IN
      group_carrier(general_linear_group(infinite_adele_ring l))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:complex^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m':complex^2^2` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

let LSKT_TRANSPORT_CUT_SUBMODULE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (ch:(B->real)->complex^2^2->complex)
    (hh:((B->complex)->complex)^2^2->complex).
     sg IN group_carrier(galois_group (k,l) h) /\
     (!w w' m m'.
        w IN infinite_places l /\ w' IN infinite_places l /\
        (w' IN real_infinite_places l <=> w IN real_infinite_places l) /\
        (m' = m \/
         ~(w IN real_infinite_places l) /\ m' = (lambda i j. cnj(m$i$j)))
        ==> ch w' m' = ch w m) /\
     hh IN arch_factor_cut_submodule l ((\w. 1),(\w i. 1,(\m r s. ch w m)))
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then hh (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
              else Cx(&0)) IN
         arch_factor_cut_submodule l ((\w. 1),(\w i. 1,(\m r s. ch w m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hc") MP_TAC)) THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `i < 1 <=> i = 0`; SING_GSPEC;
              IMAGE_CLAUSES; UNIONS_1; arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[LSKT_SPAN_SPAN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp")) THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->real`]
    LSKT_TRANSPORT_INCL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':B->real`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "incl")))) THEN
  USE_THEN "sp" (MP_TAC o SPEC `w':B->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `gs:num->((B->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN
         `tt:num->num->((B->complex)->complex)^2^2->complex`
         (X_CHOOSE_THEN `cc0:num->num->complex` (LABEL_TAC "gen")) o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
       ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:num->complex`;
    `\(i:num) (x:((B->complex)->complex)^2^2).
        if x IN group_carrier
                  (general_linear_group(infinite_adele_ring (l:B ring)))
        then (gs:num->((B->complex)->complex)^2^2->complex) i
               (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
        else Cx(&0)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`\(j:num) (x:((B->complex)->complex)^2^2).
          if x IN group_carrier
                    (general_linear_group(infinite_adele_ring (l:B ring)))
          then (tt:num->num->((B->complex)->complex)^2^2->complex) i j
                 (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
          else Cx(&0)`;
      `(cc0:num->num->complex) i`] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `ch:(B->real)->complex^2^2->complex`; `w:B->real`; `w':B->real`;
      `(tt:num->num->((B->complex)->complex)^2^2->complex) i`;
      `(cc0:num->num->complex) i`;
      `(gs:num->((B->complex)->complex)^2^2->complex) i`]
     LSKT_TRANSPORT_GEN) THEN
    ANTS_TAC THENL
     [USE_THEN "gen" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
      USE_THEN "incl" (MP_TAC o SPEC `m:complex^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m':complex^2^2` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* The transport keeps the K-types cbd_ktypes.                               *)

let LSKT_TRANSPORT_BI_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (wt:int)
    (fa:((B->complex)->complex)^2^2->complex).
     sg IN group_carrier(galois_group (k,l) h) /\
     is_arch_factor_bi_finite l
       (arch_type_of_char (cbd_weight_type l wt)) fa
     ==> is_arch_factor_bi_finite l
           (arch_type_of_char (cbd_weight_type l wt))
           (\x. if x IN group_carrier
                         (general_linear_group(infinite_adele_ring l))
                then fa (ring_matrix_map
                           (infinite_adele_transport (l,l) sg) x)
                else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:2`,`:N`] LSKT_TRANSPORT_FACTS)) THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_rep_dual] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring (l:B ring)))
           then if group_inv (general_linear_group(infinite_adele_ring l)) x
                   IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
                then (fa:((B->complex)->complex)^2^2->complex)
                       (ring_matrix_map (infinite_adele_transport (l,l) sg)
                          (group_inv
                             (general_linear_group(infinite_adele_ring l))
                             x))
                else Cx(&0)
           else Cx(&0)) =
      (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring l))
           then if ring_matrix_map (infinite_adele_transport (l,l) sg) x
                   IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
                then fa (group_inv
                           (general_linear_group(infinite_adele_ring l))
                           (ring_matrix_map
                              (infinite_adele_transport (l,l) sg) x))
                else Cx(&0)
           else Cx(&0))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `cbd_weight_type (l:B ring) wt`;
      `\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring (l:B ring)))
           then (fa:((B->complex)->complex)^2^2->complex)
                  (group_inv (general_linear_group(infinite_adele_ring l))
                     x)
           else Cx(&0)`]
     LSKT_TRANSPORT_CUT_SUBMODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[cbd_weight_type] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `\(w:B->real) (m:complex^2^2).
          cbd_weight_type (l:B ring) wt w
            (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1))`;
      `fa:((B->complex)->complex)^2^2->complex`]
     LSKT_TRANSPORT_CUT_SUBMODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[cbd_weight_type] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The matrix of a transported matrix at an embedding.                       *)

let LSKT_TRANSPORT_COMP = prove
 (`!(l:B ring) (sg:B->B) (x:((B->complex)->complex)^2^2) (e:B->complex).
     e IN complex_embeddings l
     ==> ((lambda i j.
            ((ring_matrix_map (infinite_adele_transport (l,l) sg) x)$i$j) e)
          :complex^2^2) =
         (lambda i j. (x$i$j) (RESTRICTION (ring_carrier l) (e o sg)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT;
               infinite_adele_transport; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* LS_ARCH_TRANSPORT_CUTOFF.                                                 *)
(* ------------------------------------------------------------------------- *)

let LS_ARCH_TRANSPORT_CUTOFF = prove
 (`!(k:A ring) (l:B ring) h sg fa.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     fa IN cbd_arch_algebra l (cbd_ktypes l)
     ==> (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
         l))
              then fa(ring_matrix_map (infinite_adele_transport (l,l) sg) x)
              else Cx(&0)) IN
         cbd_arch_algebra l (cbd_ktypes l) /\
         (arch_bi_invariant l fa
          ==> arch_bi_invariant l
                (\x. if x IN
                    group_carrier(general_linear_group(infinite_adele_ring l))
                     then fa(ring_matrix_map
                               (infinite_adele_transport (l,l) sg) x)
                     else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:2`,`:N`] LSKT_TRANSPORT_FACTS)) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `(fa:((B->complex)->complex)^2^2->complex) IN
      cbd_arch_algebra l (cbd_ktypes l)` THEN
    REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `faj:num->((B->complex)->complex)^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "fj") SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\(j:num) (x:((B->complex)->complex)^2^2).
          if x IN group_carrier
                    (general_linear_group(infinite_adele_ring (l:B ring)))
          then (faj:num->((B->complex)->complex)^2^2->complex) j
                 (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
          else Cx(&0)`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `chi:(B->real)->complex^2^2->complex` THEN
      REWRITE_TAC[cbd_ktypes; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `wt:int`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `wt:int` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC LSKT_TRANSPORT_TEST_FACTOR THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC LSKT_TRANSPORT_BI_FINITE THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]];
    ALL_TAC] THEN
  REWRITE_TAC[arch_bi_invariant] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "bi") THEN
  MAP_EVERY X_GEN_TAC
   [`y:((B->complex)->complex)^2^2`; `m1:((B->complex)->complex)^2^2`;
    `m2:((B->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (l:B ring)) m1
      (y:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l)) /\
    ring_matrix_mul (infinite_adele_ring l)
      (ring_matrix_mul (infinite_adele_ring l) m1 y) m2 IN
    group_carrier(general_linear_group(infinite_adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN USE_THEN "bi" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LSKT_TRANSPORT_COMP; COMPLEX_EMBEDDINGS_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_ACCEPTED: the transport permutes the infinite places, so the *)
(* cut-off transport of a pure tensor of functions invariant under U(2) on   *)
(* both sides is the pure tensor of the permuted family.                     *)
(* ------------------------------------------------------------------------- *)

(* A function invariant under U(2) on both sides takes the same value at an  *)
(* invertible matrix and at its conjugate.                                   *)

let LSKT_U2_CNJ_MAT2 = prove
 (`!(ph:complex^2^2->complex) a b c d.
     cbd_real_u2_bi_invariant ph /\ ~(a * d - b * c = Cx(&0))
     ==> ph(ring_mat2 (cnj a) (cnj b) (cnj c) (cnj d)) =
         ph(ring_mat2 a b c d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`a:complex`; `b:complex`; `c:complex`; `d:complex`] o
   MATCH_MP CR_U2_BI_INVARIANT_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `ring_mat2 (cnj a) (cnj c) (cnj b) (cnj d):complex^2^2` o
   MATCH_MP CR_ADELIC_U2_BI_INVARIANT_TRANSP) THEN
  REWRITE_TAC[CR_ADELIC_COMPLEX_TRANSP_MAT2]);;

let LSKT_U2_CNJ = prove
 (`!(ph:complex^2^2->complex) (c:complex^2^2).
     cbd_real_u2_bi_invariant ph /\
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> ph((lambda i j. cnj(c$i$j)):complex^2^2) = ph c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LSKT_CNJ_MATRIX] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
   [RING_MAT2_EXPAND] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
  MATCH_MP_TAC LSKT_U2_CNJ_MAT2 THEN ASM_REWRITE_TAC[]);;

(* The matrix of a matrix of infinite adeles at the conjugate embedding.     *)

let LSKT_COMP_CNJ = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) (s:B->complex).
     ring_matrix (infinite_adele_ring l) x /\ s IN complex_embeddings l
     ==> ((lambda i j. (x$i$j) (RESTRICTION (ring_carrier l) (cnj o s)))
          :complex^2^2) =
         (lambda i j. cnj(((lambda i j. (x$i$j) s):complex^2^2)$i$j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_SIMP_TAC[]);;

(* The place of the chosen embedding of w composed with an automorphism f    *)
(* (inverse f'), and back.                                                   *)

let LSKT_PLACE_SHIFT = prove
 (`!(l:B ring) (f:B->B) (f':B->B) w.
     ring_homomorphism (l,l) f /\ ring_homomorphism (l,l) f' /\
     (!x. f'(f x) = x) /\ (!x. f(f' x) = x) /\
     w IN infinite_places l
     ==> (\x. norm(RESTRICTION (ring_carrier l)
                    (infinite_place_embedding l w o f) x)) IN
         infinite_places l /\
         (\x. norm(RESTRICTION (ring_carrier l)
                    (infinite_place_embedding l
                       (\x. norm(RESTRICTION (ring_carrier l)
                               (infinite_place_embedding l w o f) x)) o f')
                    x)) = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ew = infinite_place_embedding (l:B ring) w` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B->B`; `f':B->B`; `ew:B->complex`]
    LSKT_EMBEDDING_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = RESTRICTION (ring_carrier (l:B ring)) ((ew:B->complex) o (f:B->B))`
  THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(\x. norm((s:B->complex) x)) IN infinite_places (l:B ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `s:B->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `\x:B. norm((s:B->complex) x)`]
    INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `es = infinite_place_embedding (l:B ring) (\x. norm((s:B->complex) x))`
  THEN DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier (l:B ring)) ((s:B->complex) o (f':B->B)) = ew`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `f:B->B`; `ew:B->complex`]
      LSKT_EMBEDDING_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier (l:B ring))
      (RESTRICTION (ring_carrier l) (cnj o (s:B->complex)) o (f':B->B)) =
    RESTRICTION (ring_carrier l) (cnj o (ew:B->complex))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `f:B->B`; `s:B->complex`]
      LSKT_EMBEDDING_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier (l:B ring)) ((es:B->complex) o (f':B->B)) IN
    complex_embeddings l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `f:B->B`; `es:B->complex`]
      LSKT_EMBEDDING_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ew:B->complex`;
    `RESTRICTION (ring_carrier (l:B ring)) ((es:B->complex) o (f':B->B))`]
   COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* The cut-off transport of a pure tensor.                                   *)

let LSKT_TRANSPORT_TENSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (f:(B->real)->complex^2^2->complex).
     sg IN group_carrier(galois_group (k,l) h) /\
     (!w. w IN infinite_places l ==> cbd_real_u2_bi_invariant (f w))
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then cbd_arch_pure_tensor l f
                     (ring_matrix_map (infinite_adele_transport (l,l) sg) x)
              else Cx(&0)) =
         cbd_arch_pure_tensor l
           (\v. f (\x. norm(RESTRICTION (ring_carrier l)
                             (infinite_place_embedding l v o inverse sg)
                             x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u2")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:2`,`:N`] LSKT_TRANSPORT_FACTS)) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN
  ASM_CASES_TAC
   `(x:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\w:B->real. \x:B.
        norm(RESTRICTION (ring_carrier (l:B ring))
               (infinite_place_embedding l w o (sg:B->B)) x)`;
    `\v:B->real. \x:B.
        norm(RESTRICTION (ring_carrier (l:B ring))
               (infinite_place_embedding l v o inverse (sg:B->B)) x)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->real` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `inverse (sg:B->B)`; `sg:B->B`; `w:B->real`]
     LSKT_PLACE_SHIFT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`; `inverse (sg:B->B)`; `w:B->real`]
   LSKT_PLACE_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ew = infinite_place_embedding (l:B ring) w` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`; `inverse (sg:B->B)`; `ew:B->complex`]
   LSKT_EMBEDDING_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = RESTRICTION (ring_carrier (l:B ring)) ((ew:B->complex) o (sg:B->B))`
  THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`; `x:((B->complex)->complex)^2^2`; `ew:B->complex`]
   LSKT_TRANSPORT_COMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL [REFL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `x:((B->complex)->complex)^2^2`; `s:B->complex`]
   LSKT_COMP_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LSKT_U2_CNJ THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_ACCEPTED.                                                    *)
(* ------------------------------------------------------------------------- *)

let LS_TRANSPORT_ACCEPTED = prove
 (`!(k:A ring) (l:B ring) h sg fa.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     fa IN cbd_arch_accepted l
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then fa(ring_matrix_map (infinite_adele_transport (l,l) sg) x)
              else Cx(&0)) IN
         cbd_arch_accepted l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_TRANSPORT_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `fa:((B->complex)->complex)^2^2->complex`] LS_ARCH_TRANSPORT_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(rator(rand(concl th)))) = "cbd_arch_tensors"
    with Failure _ -> false)) THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `fam:num->(B->real)->complex^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") SUBST1_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (v:B->real).
        (fam:num->(B->real)->complex^2^2->complex) j
          (\x. norm(RESTRICTION (ring_carrier (l:B ring))
                      (infinite_place_embedding l v o inverse (sg:B->B))
                      x))`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `w:B->real`] THEN STRIP_TAC THEN
    USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `inverse (sg:B->B)`; `sg:B->B`; `w:B->real`]
     LSKT_PLACE_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `(fam:num->(B->real)->complex^2^2->complex) j`]
     LSKT_TRANSPORT_TENSOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPECL [`j:num`; `w:B->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:((B->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_arch_pure_tensor] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* ========================================================================= *)
(* Part 5. The fibre integral of a pure tensor at the split complex places   *)
(* (K-4): LS_K3_BC_TENSOR.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The standing facts of a cyclic extension of prime degree.                 *)
(* ------------------------------------------------------------------------- *)

let LSKT_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
         finite_extension (k,l) h /\ galois_extension (k,l) h /\
         sg IN group_carrier(galois_group (k,l) h) /\
         ~(sg = group_id(galois_group (k,l) h)) /\
         ?n. extension_degree (k,l) h = n + 2 /\ prime(n + 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `extension_degree (k:A ring,l:B ring) h`]
      GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
    MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`;
                   `{group_id (galois_group (k:A ring,l:B ring) h)}`]
      TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
    ASM_MESON_TAC[PRIME_1];
    EXISTS_TAC `extension_degree (k:A ring,l:B ring) h - 2` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    SIMP_TAC[ARITH_RULE `2 <= d ==> (d - 2) + 2 = d`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The embeddings of l above an embedding f of k: x |-> iota (sg^j x) f.     *)
(* ------------------------------------------------------------------------- *)

let LSKT_EMB_ABOVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg f j.
     ring_homomorphism (k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group (k,l) h) /\
     f IN complex_embeddings k
     ==> RESTRICTION (ring_carrier l)
           (\x. iota (group_pow (galois_group (k,l) h) sg j x) f) IN
         complex_embeddings l /\
         RESTRICTION (ring_carrier k)
           (RESTRICTION (ring_carrier l)
              (\x. iota (group_pow (galois_group (k,l) h) sg j x) f) o h) =
         f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `group_pow (galois_group (k:A ring,l:B ring) h) sg j`; `f:A->complex`]
   SPM_EMB_OVER) THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The point with given components: it is in GL2 of the infinite adeles of   *)
(* l, and its matrix at the embedding of index j above f is the matrix of    *)
(* the component of index j at f.                                            *)
(* ------------------------------------------------------------------------- *)

let LSKT_POINT_IN_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (t:num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     t IN group_carrier(product_group (0..SUC n)
            (\j. general_linear_group(infinite_adele_ring k)))
     ==> cbd_split_arch_point (k,l) h sg iota t IN
         group_carrier(general_linear_group(infinite_adele_ring l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_split_arch_point] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 2) - 1 = SUC n`] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] SPM_THETA_GL_ISO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_epimorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `t:num->((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:((B->complex)->complex)^2^2`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`; `m:((B->complex)->complex)^2^2`]
   SPM_PSI_THETA_MATRIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(m:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))`
    THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    BETA_TAC THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]);;

let LSKT_POINT_COMP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (t:num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     t IN group_carrier(product_group (0..SUC n)
            (\j. general_linear_group(infinite_adele_ring k)))
     ==> !j f. j <= SUC n /\ f IN complex_embeddings k
               ==> ((lambda i i'.
                      ((cbd_split_arch_point (k,l) h sg iota t)$i$i')
                      (RESTRICTION (ring_carrier l)
                         (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                              f))):complex^2^2) =
                   (lambda i i'. ((t j)$i$i') f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`; `t:num->((A->complex)->complex)^2^2`]
   SPM_THETA_PSI_TUPLE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[cbd_split_arch_point] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 2) - 1 = SUC n`] THEN
  DISCH_THEN(LABEL_TAC "tp") THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `f:A->complex`] THEN STRIP_TAC THEN
  USE_THEN "tp" (MP_TAC o C AP_THM `j:num`) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `i':num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The places of l above the places of k, through the embeddings             *)
(* x |-> iota (sg^j x) f above an embedding f of k.                          *)
(* ------------------------------------------------------------------------- *)

(* The embedding of index j above f, as a term.                              *)

let lskt_emb_tm =
  let tm = `RESTRICTION (ring_carrier (l:B ring))
              (\x. (iota:B->(A->complex)->complex)
                     (group_pow (galois_group (k:A ring,l) (h:A->B)) sg
                        (j:num) x) (f:A->complex))` in
  fun f j -> vsubst [f,`f:A->complex`; j,`j:num`] tm;;

(* Two embeddings above f and f' that are equal or conjugate.                *)

let LSKT_EMB_ABOVE_INJ =
  let lemma = MESON[]
   `!(r1:A->complex) r2 f f'. r1 = f /\ r2 = f' /\ r1 = r2 ==> f = f'` in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    f f' j j'.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     f IN complex_embeddings k /\ f' IN complex_embeddings k /\
     j <= SUC n /\ j' <= SUC n /\
     (RESTRICTION (ring_carrier l)
        (\x. iota (group_pow (galois_group (k,l) h) sg j x) f) =
      RESTRICTION (ring_carrier l)
        (\x. iota (group_pow (galois_group (k,l) h) sg j' x) f') \/
      RESTRICTION (ring_carrier l)
        (\x. iota (group_pow (galois_group (k,l) h) sg j x) f) =
      RESTRICTION (ring_carrier l)
        (cnj o RESTRICTION (ring_carrier l)
                 (\x. iota (group_pow (galois_group (k,l) h) sg j' x) f')))
     ==> f = f' /\ j = j' \/ f = RESTRICTION (ring_carrier k) (cnj o f')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `f:A->complex`; `j:num`] LSKT_EMB_ABOVE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `f':A->complex`; `j':num`] LSKT_EMB_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC(mk_eq(`g1:B->complex`,lskt_emb_tm `f:A->complex` `j:num`)) THEN
  ABBREV_TAC(mk_eq(`g2:B->complex`,lskt_emb_tm `f':A->complex` `j':num`))
  THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `f:A->complex = f'` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC lemma THEN
      MAP_EVERY EXISTS_TAC
       [`RESTRICTION (ring_carrier (k:A ring))
           ((g1:B->complex) o (h:A->B))`;
        `RESTRICTION (ring_carrier (k:A ring))
           ((g2:B->complex) o (h:A->B))`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SPM_EMB_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `f':A->complex`; `n:num`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    DISJ2_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `group_pow (galois_group (k:A ring,l:B ring) h) sg j'`;
      `f':A->complex`] SPM_EMB_CNJ) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `RESTRICTION (ring_carrier (k:A ring)) (cnj o f')`;
      `j':num`] LSKT_EMB_ABOVE) THEN
    ASM_SIMP_TAC[GROUP_POW; COMPLEX_EMBEDDINGS_CNJ] THEN
    ABBREV_TAC(mk_eq(`g3:B->complex`,
      lskt_emb_tm `RESTRICTION (ring_carrier (k:A ring)) (cnj o f')`
                  `j':num`)) THEN
    STRIP_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION (ring_carrier (k:A ring))
         ((g1:B->complex) o (h:A->B))`;
      `RESTRICTION (ring_carrier (k:A ring))
         ((g3:B->complex) o (h:A->B))`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* The place of the embedding of index j above the chosen embedding of v.    *)

let LSKT_EMB_ABOVE_PLACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg v j.
     ring_homomorphism (k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group (k,l) h) /\
     v IN infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         RESTRICTION (ring_carrier l)
           (\x. iota (group_pow (galois_group (k,l) h) sg j x)
                     (infinite_place_embedding k v)) IN
         complex_embeddings l /\
         (\x. norm(RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group (k,l) h) sg j x)
                          (infinite_place_embedding k v)) x)) IN
         infinite_places l /\
         (!x. x IN ring_carrier k
              ==> norm(RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group (k,l) h) sg j x)
                              (infinite_place_embedding k v)) (h x)) =
                  v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ev = infinite_place_embedding (k:A ring) v` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `ev:A->complex`; `j:num`] LSKT_EMB_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC(mk_eq(`g1:B->complex`,lskt_emb_tm `ev:A->complex` `j:num`))
  THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g1:B->complex` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier (k:A ring)) ((g1:B->complex) o (h:A->B)) x =
      (ev:A->complex) x`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* The places W v j = (the place of the embedding of index j above the       *)
(* chosen embedding of v): they are the infinite places of l, each once.     *)

let LSKT_PLACE_ABOVE_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     real_infinite_places k = {}
     ==> ?W:(A->real)->num->(B->real).
           (!v j. v IN infinite_places k /\ j <= SUC n
                  ==> W v j IN infinite_places l /\
                      (!x. x IN ring_carrier k ==> W v j (h x) = v x) /\
                      (infinite_place_embedding l (W v j) =
                       RESTRICTION (ring_carrier l)
                         (\x. iota (group_pow (galois_group (k,l) h) sg j x)
                                   (infinite_place_embedding k v)) \/
                       infinite_place_embedding l (W v j) =
                       RESTRICTION (ring_carrier l)
                         (cnj o
                          RESTRICTION (ring_carrier l)
                            (\x. iota (group_pow (galois_group (k,l) h) sg j
                                         x)
                                      (infinite_place_embedding k v))))) /\
           (!v j v' j'.
               v IN infinite_places k /\ j <= SUC n /\
               v' IN infinite_places k /\ j' <= SUC n /\ W v j = W v' j'
               ==> v = v' /\ j = j') /\
           (!w. w IN infinite_places l
                ==> ?v j. v IN infinite_places k /\ j <= SUC n /\
                          W v j = w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\(v:A->real) (j:num) (x:B).
       norm(RESTRICTION (ring_carrier (l:B ring))
              (\y. (iota:B->(A->complex)->complex)
                     (group_pow (galois_group (k:A ring,l) (h:A->B)) sg j y)
                     (infinite_place_embedding k v)) x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->real`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `v:A->real`; `j:num`] LSKT_EMB_ABOVE_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INFINITE_PLACE_EMBEDDING_CASES THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`v:A->real`; `j:num`; `v':A->real`; `j':num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `v:A->real`; `j:num`] LSKT_EMB_ABOVE_PLACE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `v':A->real`; `j':num`] LSKT_EMB_ABOVE_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      lskt_emb_tm `infinite_place_embedding (k:A ring) v'` `j':num`;
      lskt_emb_tm `infinite_place_embedding (k:A ring) v` `j:num`]
     COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `n:num`; `infinite_place_embedding (k:A ring) v`;
      `infinite_place_embedding (k:A ring) v'`; `j:num`; `j':num`]
     LSKT_EMB_ABOVE_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `v':A->real`]
      LSKT_PLACE_EMBEDDING_NOT_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LSKT_PLACE_EMBEDDING_INJ THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `ew = infinite_place_embedding (l:B ring) w` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
      `sg:B->B`; `n:num`; `ew:B->complex`] SPM_EMB_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `fk = RESTRICTION (ring_carrier (k:A ring))
             ((ew:B->complex) o (h:A->B))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ew"))))
    THEN
    MP_TAC(ISPECL [`k:A ring`; `fk:A->complex`] LSKT_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cases" o CONJUNCT1))
    THEN
    MAP_EVERY EXISTS_TAC [`\x:A. norm((fk:A->complex) x)`; `j:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `\x:A. norm((fk:A->complex) x)`]
      INFINITE_PLACE_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `ev = infinite_place_embedding (k:A ring)
             (\x. norm((fk:A->complex) x))` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REMOVE_THEN "cases" DISJ_CASES_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhand(concl th)) &&
        fst(dest_var(lhand(concl th))) = "fk")) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
        `group_pow (galois_group (k:A ring,l:B ring) h) sg j`;
        `ev:A->complex`] SPM_EMB_CNJ) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
        `sg:B->B`; `ev:A->complex`; `j:num`] LSKT_EMB_ABOVE) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NORM_CONJUGATE_EMBEDDING THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The places of l in the order of the orbit: W v j above v for j <= n + 1,  *)
(* each place above v once, and the pure tensor over l at the point with     *)
(* the components t j is the product over j of the pure tensors over k of    *)
(* the components of f at the places W v j, at t j.                          *)
(* ------------------------------------------------------------------------- *)

let LSKT_SPLIT_PLACES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     real_infinite_places k = {}
     ==> ?W:(A->real)->num->(B->real).
           (!v j. v IN infinite_places k /\ j <= SUC n
                  ==> W v j IN places_above (k,l) h v) /\
           (!v j j'. v IN infinite_places k /\ j <= SUC n /\ j' <= SUC n /\
                     W v j = W v j'
                     ==> j = j') /\
           (!v w. v IN infinite_places k /\ w IN places_above (k,l) h v
                  ==> ?j. j <= SUC n /\ W v j = w) /\
           (!(f:(B->real)->complex^2^2->complex) t.
               (!w. w IN infinite_places l
                    ==> cbd_real_u2_bi_invariant (f w)) /\
               t IN group_carrier(product_group (0..SUC n)
                      (\j. general_linear_group(infinite_adele_ring k)))
               ==> cbd_arch_pure_tensor l f
                     (cbd_split_arch_point (k,l) h sg iota t) =
                   cproduct (0..SUC n)
                     (\j. cbd_arch_pure_tensor k (\v. f (W v j)) (t j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] LSKT_PLACE_ABOVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `W:(A->real)->num->(B->real)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W1")
   (CONJUNCTS_THEN2 (LABEL_TAC "W2") (LABEL_TAC "W3"))) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->real`; `j:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    USE_THEN "W1" (MP_TAC o SPECL [`v:A->real`; `j:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    MAP_EVERY X_GEN_TAC [`v:A->real`; `j:num`; `j':num`] THEN STRIP_TAC THEN
    USE_THEN "W2" (MP_TAC o SPECL
     [`v:A->real`; `j:num`; `v:A->real`; `j':num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`v:A->real`; `w:B->real`] THEN
    REWRITE_TAC[places_above; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "W3" (MP_TAC o SPEC `w:B->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':A->real`
     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `v:A->real = v'` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `v':A->real`]
      INFINITE_PLACES_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "W1" (MP_TAC o SPECL [`v':A->real`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "w")) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f:(B->real)->complex^2^2->complex`;
    `t:num->((A->complex)->complex)^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u2") ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`; `t:num->((A->complex)->complex)^2^2`]
   LSKT_POINT_IN_GL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`; `t:num->((A->complex)->complex)^2^2`]
   LSKT_POINT_COMP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pt = cbd_split_arch_point (k:A ring,l:B ring) h sg iota t` THEN
  DISCH_THEN(LABEL_TAC "pc") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j <= SUC n
        ==> (t:num->((A->complex)->complex)^2^2) j IN
            group_carrier(general_linear_group(infinite_adele_ring
              (k:A ring)))`
  (LABEL_TAC "tj") THENL
   [UNDISCH_TAC
     `(t:num->((A->complex)->complex)^2^2) IN
      group_carrier(product_group (0..SUC n)
        (\j. general_linear_group(infinite_adele_ring (k:A ring))))` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`0..SUC n`; `infinite_places (k:A ring)`;
    `\(j:num) (v:A->real). (W:(A->real)->num->(B->real)) v j`;
    `\w:B->real. (f:(B->real)->complex^2^2->complex) w
        ((lambda i j. ((pt:((B->complex)->complex)^2^2)$i$j)
                      (infinite_place_embedding (l:B ring) w)):complex^2^2)`]
   CPRODUCT_CPRODUCT_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    USE_THEN "W2" (MP_TAC o SPECL
     [`j:A->real`; `i:num`; `j':A->real`; `i':num`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let th' = REWRITE_RULE[] th in
    let st = rand(rator(rand(concl th'))) in
    SUBGOAL_THEN (mk_eq(st,`infinite_places (l:B ring)`))
     (fun e -> MP_TAC(SYM(REWRITE_RULE[e] th')))) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `w:B->real` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `v:A->real`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "W1" (MP_TAC o SPECL [`v:A->real`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      DISCH_TAC THEN USE_THEN "W3" (MP_TAC o SPEC `w:B->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->real`
       (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`j:num`; `v:A->real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ev = infinite_place_embedding (k:A ring) v` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "pc" (MP_TAC o SPECL [`j:num`; `ev:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "W1" (MP_TAC o SPECL [`v:A->real`; `j:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `ev:A->complex`; `j:num`] LSKT_EMB_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC(mk_eq(`g1:B->complex`,lskt_emb_tm `ev:A->complex` `j:num`))
  THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [DISCH_THEN SUBST1_TAC THEN REFL_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `pt:((B->complex)->complex)^2^2`; `g1:B->complex`]
   LSKT_COMP_CNJ) THEN
  ASM_SIMP_TAC[LSKT_GL_RING_MATRIX] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LSKT_U2_CNJ THEN
  USE_THEN "tj" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  DISCH_THEN(MP_TAC o SPEC `ev:A->complex` o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of a pure tensor is an iterated convolution on GL2 of  *)
(* the infinite adeles of k.                                                 *)
(* ------------------------------------------------------------------------- *)

let LSKT_GL_HAAR_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           (arch_haar_gl2 k) /\
         second_countable
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k)
            :(((A->complex)->complex)^2^2)topology) /\
         measure_carrier (arch_haar_gl2 k) =
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SPM_ARCH_HAAR_GL2) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC HAAR_MEASURE_CARRIER THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k)
      :(((A->complex)->complex)^2^2)topology` THEN
    ASM_REWRITE_TAC[]]);;

(* A pure tensor of smooth compactly supported functions is continuous with  *)
(* compact support (the function cbd_arch_pure_tensor itself).               *)

let LSKT_TENSOR_CSUPP = prove
 (`!(k:A ring) (fs:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     (!w. w IN infinite_places k ==> smooth_compact_gl2c (fs w))
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (cbd_arch_pure_tensor k fs) /\
         ?s. compact_in
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) s /\
             !x. x IN topspace
                       (general_linear_topology (infinite_adele_ring k)
                          (infinite_adele_topology k)) /\
                 ~(x IN s)
                 ==> cbd_arch_pure_tensor k fs x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LSKT_TENSOR_CONT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC))
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:((A->complex)->complex)^2^2.
         cproduct (infinite_places (k:A ring))
           (\w. (fs:(A->real)->complex^2^2->complex) w
                  ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                   :complex^2^2))` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_arch_pure_tensor];
    EXISTS_TAC `c:((A->complex)->complex)^2^2->bool` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[cbd_arch_pure_tensor]]);;

(* The fibre integral.                                                       *)

let LSKT_BC_FIBRE =
  let lemma = prove
   (`!m (f:X->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]))
  and ext = GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
              IN_EXTENSIONAL in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     real_infinite_places k = {}
     ==> ?W:(A->real)->num->(B->real).
           (!v j. v IN infinite_places k /\ j <= SUC n
                  ==> W v j IN places_above (k,l) h v) /\
           (!v j j'. v IN infinite_places k /\ j <= SUC n /\ j' <= SUC n /\
                     W v j = W v j'
                     ==> j = j') /\
           (!v w. v IN infinite_places k /\ w IN places_above (k,l) h v
                  ==> ?j. j <= SUC n /\ W v j = w) /\
           (!a (f:(B->real)->complex^2^2->complex).
               (!w. w IN infinite_places l
                    ==> smooth_compact_gl2c (f w) /\
                        cbd_real_u2_bi_invariant (f w))
               ==> !g. g IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                       ==> cbd_split_arch_bc (k,l) h sg iota a
                             (cbd_arch_pure_tensor l f) g =
                           Cx a *
                           ITLIST
                            (\q acc x.
                               if x IN group_carrier
                                        (general_linear_group
                                           (infinite_adele_ring k))
                               then measure_integral (arch_haar_gl2 k)
                                     (\y. cbd_arch_pure_tensor k
                                            (\v. f (W v q)) y *
                                          acc (group_mul
                                                (general_linear_group
                                                   (infinite_adele_ring k))
                                                (group_inv
                                                   (general_linear_group
                                                      (infinite_adele_ring k))
                                                   y) x))
                               else Cx(&0))
                            (BUTLAST (list_of_seq (\j. j) (n + 2)))
                            (cbd_arch_pure_tensor k
                               (\v. f (W v
                                  (LAST (list_of_seq (\j. j) (n + 2))))))
                            g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] LSKT_SPLIT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `W:(A->real)->num->(B->real)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1")
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "TF")))) THEN
  USE_THEN "P1" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `f:(B->real)->complex^2^2->complex`] THEN
  DISCH_THEN(LABEL_TAC "cl") THEN
  X_GEN_TAC `g:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` LSKT_GL_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!v j. v IN infinite_places (k:A ring) /\ j <= SUC n
          ==> (W:(A->real)->num->(B->real)) v j IN infinite_places (l:B ring)`
  (LABEL_TAC "WP") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "P1" (fun p1 -> MP_TAC(MATCH_MP p1 th)))
    THEN SIMP_TAC[places_above; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_split_arch_bc] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 2) - 2 = n`;
                  ARITH_RULE `(n + 2) - 1 = SUC n`] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring))
     :(((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k)
     :(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\j:num. cbd_arch_pure_tensor (k:A ring)
               (\v. (f:(B->real)->complex^2^2->complex)
                      ((W:(A->real)->num->(B->real)) v j))`;
    `list_of_seq (\j:num. j) (n + 2)`; `n:num`]
   PI_MEASURE_TENSOR_FIBRE_INTEGRAL_LIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `q = EL i (list_of_seq (\j:num. j) (n + 2))` THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LSKT_TENSOR_CSUPP THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "WP" (MP_TAC o SPECL [`v:A->real`; `i:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i < n + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "cl" (fun cl -> MP_TAC(MATCH_MP cl th)))
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC lemma THEN
  X_GEN_TAC `c:num->((A->complex)->complex)^2^2` THEN
  ASM_REWRITE_TAC[PI_MEASURE_CARRIER; IN_CARTESIAN_PRODUCT; ext;
                  IN_NUMSEG; LE_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cx") (LABEL_TAC "cg")) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
      (group_inv (general_linear_group(infinite_adele_ring k))
         (ITLIST (group_mul (general_linear_group(infinite_adele_ring k)))
                 (list_of_seq (c:num->((A->complex)->complex)^2^2) (SUC n))
                 (group_id (general_linear_group(infinite_adele_ring k)))))
      g IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_INV THEN
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cg" MATCH_MP_TAC THEN
    UNDISCH_TAC `i < SUC n` THEN ARITH_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let tt = rand(rand(lhand w)) in
    USE_THEN "TF" (MP_TAC o ISPECL
     [`f:(B->real)->complex^2^2->complex`; tt])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "cl" (fun cl -> MP_TAC(MATCH_MP cl th)))
      THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; ext; IN_NUMSEG; LE_0]
    THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `~(j = SUC n) /\ ~(j <= n)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(j <= SUC n)` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "cx" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      COND_CASES_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "cg" MATCH_MP_TAC THEN
      UNDISCH_TAC `j <= SUC n` THEN UNDISCH_TAC `~(j = SUC n)` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `j <= SUC n ==> j < n + 2`] THEN
  REWRITE_TAC[ADD1]);;

(* ------------------------------------------------------------------------- *)
(* The indices 0..n+1 as a list in the order of the fibre integral: the last *)
(* index first.                                                              *)
(* ------------------------------------------------------------------------- *)

let LSKT_ORBIT_LIST = prove
 (`!n. ?a l'. BUTLAST (list_of_seq (\j:num. j) (n + 2)) = l' /\
              LAST (list_of_seq (\j:num. j) (n + 2)) = a /\
              LENGTH l' = n + 1 /\
              (!j. MEM j (CONS a l') <=> j <= SUC n) /\
              PAIRWISE (\i j. ~(i = j)) (CONS a l')`,
  GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`n + 1`; `list_of_seq (\j:num. j) (n + 1)`] THEN
  SUBGOAL_THEN `!N j. MEM j (list_of_seq (\j:num. j) N) <=> j < N`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN REPEAT GEN_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. PAIRWISE (\i j. ~(i = j)) (list_of_seq (\j:num. j) N)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_of_seq; PAIRWISE; PAIRWISE_APPEND; ALL; MEM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`; list_of_seq; BUTLAST_APPEND;
              LAST_APPEND; NOT_CONS_NIL; BUTLAST; LAST; APPEND_NIL;
              LENGTH_LIST_OF_SEQ] THEN
  ASM_REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  CONJ_TAC THEN GEN_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The iterated cut-off convolution of pure tensors, when the convolution of *)
(* two pure tensors is c0 times the pure tensor of the convolutions of the   *)
(* components.                                                               *)
(* ------------------------------------------------------------------------- *)

let LSKT_TENSOR_CONV_ITLIST = prove
 (`!(k:A ring) (m:(complex^2^2)measure_space) c0.
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m /\
     (!f1 f2.
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f1 v) /\
                 cbd_real_u2_bi_invariant (f1 v)) /\
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f2 v) /\
                 cbd_real_u2_bi_invariant (f2 v))
        ==> !x. x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> measure_integrable (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) /\
                    measure_integral (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) =
                    Cx c0 *
                    cbd_arch_pure_tensor k
                      (\v. cbd_real_gl2c_conv m (f1 v) (f2 v)) x)
     ==> !(ff:K->(A->real)->complex^2^2->complex) f0 l.
           (!q v. MEM q l /\ v IN infinite_places k
                  ==> smooth_compact_gl2c (ff q v) /\
                      cbd_real_u2_bi_invariant (ff q v)) /\
           (!v. v IN infinite_places k
                ==> smooth_compact_gl2c (f0 v) /\
                    cbd_real_u2_bi_invariant (f0 v))
           ==> ITLIST
                (\q acc x.
                   if x IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then measure_integral (arch_haar_gl2 k)
                         (\y. cbd_arch_pure_tensor k (ff q) y *
                              acc (group_mul
                                    (general_linear_group
                                       (infinite_adele_ring k))
                                    (group_inv
                                       (general_linear_group
                                          (infinite_adele_ring k)) y) x))
                   else Cx(&0)) l (cbd_arch_pure_tensor k f0) =
               (\x. Cx(c0 pow (LENGTH l)) *
                    cbd_arch_pure_tensor k
                      (\v. ITLIST (\q acc. cbd_real_gl2c_conv m (ff q v) acc)
                                  l (f0 v)) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")) THEN
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[ITLIST; LENGTH; real_pow; COMPLEX_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cq") (LABEL_TAC "cz")) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "cq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cz" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ITLIST; LENGTH; real_pow] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_arch_pure_tensor; COMPLEX_MUL_RZERO]] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "A" (MP_TAC o SPECL
   [`(ff:K->(A->real)->complex^2^2->complex) h`;
    `\v:A->real.
        ITLIST (\q acc. cbd_real_gl2c_conv m
                  ((ff:K->(A->real)->complex^2^2->complex) q v) acc)
               t ((f0:(A->real)->complex^2^2->complex) v)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "cq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[] (ISPECL
     [`cbd_real_gl2c_conv (m:(complex^2^2)measure_space)`;
      `\ph:complex^2^2->complex.
          smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
      `\q:K. (ff:K->(A->real)->complex^2^2->complex) q v`]
     ITLIST_OP_CLOSED)) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[CR_CONV_CLASS_C]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "cq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o BETA_RULE o SPEC `Cx(c0 pow LENGTH (t:K list))` o
    MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) ASSUME_TAC) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV o ABS_CONV)
   [COMPLEX_RING `(t1:complex) * a * b = a * t1 * b`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* LS_K3_BC_TENSOR from three facts on convolutions: the convolution of two  *)
(* pure tensors on GL2 of the infinite adeles of k (with its constant), and  *)
(* commutativity and associativity of the convolution on GL2(C).             *)
(* ------------------------------------------------------------------------- *)

let LSKT_K3_BC_TENSOR_COND = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (iota:B->(A->complex)->complex) m.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     arch_algebra_embedding (k,l) h iota /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m /\
     (?c0. &0 < c0 /\
           !f1 f2.
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f1 v) /\
                 cbd_real_u2_bi_invariant (f1 v)) /\
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f2 v) /\
                 cbd_real_u2_bi_invariant (f2 v))
        ==> !x. x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> measure_integrable (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) /\
                    measure_integral (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) =
                    Cx c0 *
                    cbd_arch_pure_tensor k
                      (\v. cbd_real_gl2c_conv m (f1 v) (f2 v)) x) /\
     (!a b. smooth_compact_gl2c a /\ cbd_real_u2_bi_invariant a /\
            smooth_compact_gl2c b /\ cbd_real_u2_bi_invariant b
            ==> cbd_real_gl2c_conv m a b = cbd_real_gl2c_conv m b a) /\
     (!a b c. smooth_compact_gl2c a /\ smooth_compact_gl2c b /\
              smooth_compact_gl2c c
              ==> cbd_real_gl2c_conv m (cbd_real_gl2c_conv m a b) c =
                  cbd_real_gl2c_conv m a (cbd_real_gl2c_conv m b c))
     ==> ?c. &0 < c /\
             !a f ws.
                (!w. w IN infinite_places l
                     ==> smooth_compact_gl2c (f w) /\
                         cbd_real_u2_bi_invariant (f w)) /\
                (!v. v IN infinite_places k
                     ==> set_of_list (ws v) = places_above (k,l) h v /\
                         PAIRWISE (\w w'. ~(w = w')) (ws v))
                ==> cbd_split_arch_bc (k,l) h sg iota a
                      (cbd_arch_pure_tensor l f) =
                    (\x. Cx(a * c) *
                         cbd_arch_pure_tensor k
                           (\v. ITLIST
                                  (\w acc. cbd_real_gl2c_conv m (f w) acc)
                                  (TL (ws v)) (f (HD (ws v))))
                           x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c0:real`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")))
       (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "AS"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] LSKT_BC_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(A->real)->num->(B->real)`
   (CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2 (LABEL_TAC "P2")
     (CONJUNCTS_THEN2 (LABEL_TAC "P3") (LABEL_TAC "FB"))))) THEN
  X_CHOOSE_THEN `jl:num` (X_CHOOSE_THEN `lq:num list` STRIP_ASSUME_TAC)
   (SPEC `n:num` LSKT_ORBIT_LIST) THEN
  SUBGOAL_THEN `jl <= SUC n /\ (!q. MEM q (lq:num list) ==> q <= SUC n)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  EXISTS_TAC `c0 pow (n + 1)` THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:real`; `f:(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "ws")) THEN
  SUBGOAL_THEN
   `!v j. v IN infinite_places (k:A ring) /\ j <= SUC n
          ==> smooth_compact_gl2c
                ((f:(B->real)->complex^2^2->complex)
                 ((W:(A->real)->num->(B->real)) v j)) /\
              cbd_real_u2_bi_invariant (f (W v j))`
  (LABEL_TAC "clW") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "P1" (fun p1 -> MP_TAC(MATCH_MP p1 th)))
    THEN REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    DISCH_THEN(fun th ->
      USE_THEN "cl" (fun cl -> ACCEPT_TAC(MATCH_MP cl (CONJUNCT1 th))));
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_split_arch_bc; cbd_arch_pure_tensor;
                    COMPLEX_MUL_RZERO]] THEN
  REMOVE_THEN "FB" (MP_TAC o SPECL
   [`a:real`; `f:(B->real)->complex^2^2->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "cl" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(complex^2^2)measure_space`; `c0:real`]
   (INST_TYPE [`:num`,`:K`] LSKT_TENSOR_CONV_ITLIST)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "A" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`\(q:num) (v:A->real).
        (f:(B->real)->complex^2^2->complex)
        ((W:(A->real)->num->(B->real)) v q)`;
    `\v:A->real.
        (f:(B->real)->complex^2^2->complex)
        ((W:(A->real)->num->(B->real)) v jl)`;
    `lq:num list`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "clW" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN
  USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "set") (LABEL_TAC "pw")) THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`cbd_real_gl2c_conv (m:(complex^2^2)measure_space)`;
    `\ph:complex^2^2->complex.
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
    `f:(B->real)->complex^2^2->complex`] ITLIST_OP_SAME_SET)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CR_CONV_CLASS_C];
      REPEAT STRIP_TAC THEN USE_THEN "B" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`p1:complex^2^2->complex`; `p2:complex^2^2->complex`;
        `p3:complex^2^2->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "AS" (MP_TAC o SPECL
       [`p1:complex^2^2->complex`; `p2:complex^2^2->complex`;
        `p3:complex^2^2->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "B" (MP_TAC o SPECL
       [`p1:complex^2^2->complex`; `p2:complex^2^2->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "AS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`MAP ((W:(A->real)->num->(B->real)) v) (CONS jl lq)`;
    `(ws:(A->real)->(B->real)list) v`]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[MAP; HD; TL; ITLIST_MAP])] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP; NOT_CONS_NIL];
    DISCH_TAC THEN REMOVE_THEN "set" MP_TAC THEN
    ASM_REWRITE_TAC[set_of_list] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    USE_THEN "P1" (MP_TAC o SPECL [`v:A->real`; `jl:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    REWRITE_TAC[PAIRWISE_MAP] THEN MATCH_MP_TAC PAIRWISE_IMPLIES THEN
    EXISTS_TAC `\i j:num. ~(i = j)` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "P2" (MP_TAC o SPECL [`v:A->real`; `i:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    USE_THEN "pw" ACCEPT_TAC;
    X_GEN_TAC `w:B->real` THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM IN_SET_OF_LIST] THEN
    ASM_REWRITE_TAC[MEM_MAP] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "P1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "P3" (MP_TAC o SPECL [`v:A->real`; `w:B->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:B->real` THEN ASM_REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "clW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Commutativity of the convolution on GL2(C) of functions invariant under   *)
(* U(2) on both sides: the Gelfand trick with the transposition              *)
(* (ANTI_INVOLUTION_HAAR_CONV_KER_COMM of FLT/convantiinvol.ml).             *)
(* ------------------------------------------------------------------------- *)

(* A smooth compactly supported function on GL2(C) vanishes at the singular  *)
(* matrices.                                                                 *)

let LSKT_SMOOTH_COMPACT_SINGULAR = prove
 (`!(f:complex^2^2->complex) c.
     smooth_compact_gl2c f /\ ring_matrix_det complex_ring c = Cx(&0)
     ==> f c = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `s:real^8->bool` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC (lskt_d8 `c:complex^2^2`) o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[CR_ADELIC_C8_COORDS] THEN MESON_TAC[]);;

(* The transposition of complex 2 x 2 matrices.                              *)

let LSKT_TRANSP_TRANSP = prove
 (`!g:complex^2^2.
     ((lambda i j. ((lambda i j. g$j$i):complex^2^2)$j$i):complex^2^2) = g`,
  REWRITE_TAC[FORALL_RING_MAT2; CR_ADELIC_COMPLEX_TRANSP_MAT2]);;

let LSKT_TRANSP_DET = prove
 (`!g:complex^2^2.
     ring_matrix_det complex_ring ((lambda i j. g$j$i):complex^2^2) =
     ring_matrix_det complex_ring g`,
  REWRITE_TAC[FORALL_RING_MAT2; CR_ADELIC_COMPLEX_TRANSP_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let LSKT_TRANSP_INV = prove
 (`!g:complex^2^2.
     ring_matrix_inv complex_ring ((lambda i j. g$j$i):complex^2^2) =
     (lambda i j. (ring_matrix_inv complex_ring g)$j$i)`,
  REWRITE_TAC[FORALL_RING_MAT2; CR_ADELIC_COMPLEX_TRANSP_MAT2;
              COMPLEX_RING_MATRIX_INV_MAT2] THEN
  REPEAT GEN_TAC THEN
  SUBST1_TAC(COMPLEX_RING `(a:complex) * d - c * b = a * d - b * c`) THEN
  REFL_TAC);;

let LSKT_GL2C_TRANSP_CONTINUOUS = prove
 (`continuous_map
     (general_linear_topology complex_ring euclidean,
      general_linear_topology complex_ring euclidean)
     (\g:complex^2^2. (lambda i j. g$j$i):complex^2^2)`,
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `complex_ring`; `euclidean:(complex)topology`;
    `\g:complex^2^2. (lambda i j. g$j$i):complex^2^2`]
   CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CR_CONV_GL2C_IN_CARRIER;
              LSKT_TRANSP_DET; LSKT_TRANSP_INV] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `euclidean:(complex)topology`; `j:num`; `i:num`]
   (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES]);;

(* Invariance under conjugation by a unitary matrix.                         *)

let LSKT_U2_CONJ = prove
 (`!(ph:complex^2^2->complex) (k:complex^2^2) (y:complex^2^2).
     cbd_real_u2_bi_invariant ph /\ complex_row_isometry k
     ==> ph(ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring k y)
              (ring_matrix_inv complex_ring k)) = ph y`,
  REWRITE_TAC[cbd_real_u2_bi_invariant] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_INV]);;

(* The commutativity.                                                        *)

let LSKT_GL2C_CONV_COMM =
  let glinv = CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and glmul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)) in
  prove
 (`!(m:(complex^2^2)measure_space) a b.
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m /\
     smooth_compact_gl2c a /\ cbd_real_u2_bi_invariant a /\
     smooth_compact_gl2c b /\ cbd_real_u2_bi_invariant b
     ==> cbd_real_gl2c_conv m a b = cbd_real_gl2c_conv m b a`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex^2^2` THEN
  ASM_CASES_TAC `ring_matrix_det complex_ring (z:complex^2^2) = Cx(&0)`
  THENL
   [MP_TAC(ISPECL
     [`m:(complex^2^2)measure_space`; `a:complex^2^2->complex`;
      `b:complex^2^2->complex`] CR_ADELIC_GL2C_CONV_SINGULAR) THEN
    MP_TAC(ISPECL
     [`m:(complex^2^2)measure_space`; `b:complex^2^2->complex`;
      `a:complex^2^2->complex`] CR_ADELIC_GL2C_CONV_SINGULAR) THEN
    ASM_SIMP_TAC[LSKT_SMOOTH_COMPACT_SINGULAR];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_real_gl2c_conv] THEN
  MP_TAC(REWRITE_RULE[glinv; glmul] (ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `m:(complex^2^2)measure_space`;
    `\g:complex^2^2. (lambda i j. g$j$i):complex^2^2`;
    `{v:complex^2^2 | complex_row_isometry v /\
                      ring_matrix_det complex_ring v = Cx(&1)}`;
    `a:complex^2^2->complex`; `b:complex^2^2->complex`; `z:complex^2^2`]
   ANTI_INVOLUTION_HAAR_CONV_KER_COMM)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CR_GL2C_SECOND_COUNTABLE; LSKT_GL2C_TRANSP_CONTINUOUS;
                  CR_CONV_GL2C_IN_CARRIER; LSKT_TRANSP_DET;
                  LSKT_TRANSP_TRANSP; CR_ADELIC_COMPLEX_TRANSP_MUL;
                  SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_topology complex_ring euclidean
       :(complex^2^2)topology`;
      `m:(complex^2^2)measure_space`] FIELD_GL2_HAAR_RIGHT_INV_INVARIANT) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; CR_GL2C_SECOND_COUNTABLE] THEN
    SIMP_TAC[];
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
    X_CHOOSE_THEN `v:complex^2^2` STRIP_ASSUME_TAC
     (SPEC `x:complex^2^2` COMPLEX_SU2_THETA_DATUM) THEN
    EXISTS_TAC `v:complex^2^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM glmul; GSYM glinv] THEN
    SUBGOAL_THEN
     `(v:complex^2^2) IN group_carrier(general_linear_group complex_ring) /\
      ((lambda i j. (x:complex^2^2)$j$i):complex^2^2) IN
      group_carrier(general_linear_group complex_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER; LSKT_TRANSP_DET; CX_INJ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LSKT_U2_CONJ THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LSKT_U2_CONJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two pure tensors on GL2 of the infinite adeles of k is *)
(* a positive constant times the pure tensor of the convolutions of the      *)
(* components (the fact (A') of LSKT_K3_BC_TENSOR_COND).                     *)
(* ------------------------------------------------------------------------- *)

let LSKT_TENSOR_CONV =
  let glinv = CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and glmul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)) in
  prove
 (`!(k:A ring) (m:(complex^2^2)measure_space).
     number_field k /\ real_infinite_places k = {} /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m
     ==> ?c0. &0 < c0 /\
           !f1 f2.
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f1 v) /\
                 cbd_real_u2_bi_invariant (f1 v)) /\
        (!v. v IN infinite_places k
             ==> smooth_compact_gl2c (f2 v) /\
                 cbd_real_u2_bi_invariant (f2 v))
        ==> !x. x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> measure_integrable (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) /\
                    measure_integral (arch_haar_gl2 k)
                      (\y. cbd_arch_pure_tensor k f1 y *
                           cbd_arch_pure_tensor k f2
                             (group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y) x)) =
                    Cx c0 *
                    cbd_arch_pure_tensor k
                      (\v. cbd_real_gl2c_conv m (f1 v) (f2 v)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LSKT_COORD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `pl:num->A->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 (LABEL_TAC "e2")
     (CONJUNCTS_THEN2 (LABEL_TAC "e3") MP_TAC))))) THEN
  ABBREV_TAC
   `th = \x:((A->complex)->complex)^2^2.
           RESTRICTION (0..r)
            (\j. ring_matrix_map
                   (\z. z (infinite_place_embedding (k:A ring)
                             ((pl:num->A->real) j))) x:complex^2^2)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LSKT_GL_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring))
     :(((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k)
     :(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `m:(complex^2^2)measure_space`; `r:num`;
    `th:((A->complex)->complex)^2^2->num->complex^2^2`]
   (INST_TYPE [`:2`,`:N`] HAAR_MEASURE_POWER_COORDINATES_INTEGRAL)) THEN
  ASM_REWRITE_TAC[CR_GL2C_SECOND_COUNTABLE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "push"))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`f1:(A->real)->complex^2^2->complex`;
    `f2:(A->real)->complex^2^2->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(z:((A->complex)->complex)^2^2) j.
       j <= r
       ==> (th:((A->complex)->complex)^2^2->num->complex^2^2) z j =
           (lambda i i'. (z$i$i')
                         (infinite_place_embedding (k:A ring) (pl j)))`
  (LABEL_TAC "thj") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "th" THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0;
                    INFINITE_ADELE_MATRIX_LAMBDA_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= r ==> (pl:num->A->real) j IN infinite_places (k:A ring)`
  (LABEL_TAC "plj") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "e1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `hj = \(j:num) (u:complex^2^2).
            (f1:(A->real)->complex^2^2->complex) (pl j) u *
            (f2:(A->real)->complex^2^2->complex) (pl j)
              (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring u)
                 ((th:((A->complex)->complex)^2^2->num->complex^2^2) x j))`
  THEN
  SUBGOAL_THEN
   `!j. j <= r
        ==> measure_integrable (m:(complex^2^2)measure_space)
              ((hj:num->complex^2^2->complex) j) /\
            continuous_map
              (general_linear_topology complex_ring euclidean,euclidean)
              (hj j) /\
            ?s. compact_in (general_linear_topology complex_ring euclidean)
                  s /\
                !u. u IN topspace
                      (general_linear_topology complex_ring euclidean) /\
                    ~(u IN s)
                    ==> hj j u = Cx(&0)`
  (LABEL_TAC "hjf") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "plj" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "c1" (MP_TAC o SPEC `(pl:num->A->real) j`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "c2" (MP_TAC o SPEC `(pl:num->A->real) j`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(TAUT `(b /\ c) /\ (b /\ c ==> a) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "hj" THEN CONJ_TAC THENL
       [MATCH_MP_TAC CR_CONV_INTEGRAND_CONTINUOUS_C THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPEC `(f1:(A->real)->complex^2^2->complex) (pl (j:num))`
          LSKT_GL2C_CONT_SUPPORT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
      STRIP_TAC THEN
      MATCH_MP_TAC LSKT_HAAR_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group complex_ring:(complex^2^2)group`;
        `general_linear_topology complex_ring euclidean
         :(complex^2^2)topology`] THEN
      ASM_REWRITE_TAC[CR_GL2C_SECOND_COUNTABLE] THEN
      EXISTS_TAC `s:complex^2^2->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `m:(complex^2^2)measure_space`; `hj:num->complex^2^2->complex`;
    `r:num`] PI_MEASURE_TENSOR_PRODUCT_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CR_GL2C_SECOND_COUNTABLE] THEN
    USE_THEN "hjf" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pint") (LABEL_TAC "pval")) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `hj:num->complex^2^2->complex`; `r:num`]
   CPRODUCT_TENSOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "hjf" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CONTINUOUS_IMP_BOREL_MEASURABLE_MAP o
    CONJUNCT1) THEN
  USE_THEN "push" (fun th ->
    FIRST_ASSUM(MP_TAC o MATCH_MP th o check (fun t ->
      can (find_term (fun u -> is_const u &&
             fst(dest_const u) = "borel_measurable_map")) (concl t)))) THEN
  SUBGOAL_THEN
   `!y. y IN measure_carrier (arch_haar_gl2 (k:A ring))
        ==> (\y. cbd_arch_pure_tensor k
                   (f1:(A->real)->complex^2^2->complex) y *
                 cbd_arch_pure_tensor k
                   (f2:(A->real)->complex^2^2->complex)
                   (group_mul
                      (general_linear_group(infinite_adele_ring k))
                      (group_inv
                         (general_linear_group(infinite_adele_ring k)) y)
                      x)) y =
            ((\c:num->complex^2^2.
                 cproduct (0..r)
                   (\j. (hj:num->complex^2^2->complex) j (c j))) o
             (th:((A->complex)->complex)^2^2->num->complex^2^2)) y`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th; ETA_AX]) THENL
   [ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
        (group_inv (general_linear_group(infinite_adele_ring k))
           (y:((A->complex)->complex)^2^2)) x IN
      group_carrier(general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[cbd_arch_pure_tensor] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:num`; `pl:num->A->real`]
      LSKT_TENSOR_ENUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[GSYM CPRODUCT_MUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN EXPAND_TAC "hj" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(th:((A->complex)->complex)^2^2->num->complex^2^2)
        (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
           (group_inv (general_linear_group(infinite_adele_ring k)) y) x)
        j =
      ring_matrix_mul complex_ring
        (ring_matrix_inv complex_ring (th y j)) (th x j)`
    MP_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
        check (fun t -> can (find_term (fun u -> is_const u &&
          fst(dest_const u) = "group_isomorphism")) (concl t))) THEN
      SUBGOAL_THEN
       `(th:((A->complex)->complex)^2^2->num->complex^2^2)
          (group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
             (group_inv (general_linear_group(infinite_adele_ring k)) y)
             x) =
        group_mul (product_group (0..r)
                     (\j:num. general_linear_group complex_ring))
          (group_inv (product_group (0..r)
                        (\j:num. general_linear_group complex_ring))
             (th y)) (th x)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun t ->
          ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ]
                         GROUP_HOMOMORPHISM_MUL) t;
                       MATCH_MP (REWRITE_RULE[IMP_CONJ]
                         GROUP_HOMOMORPHISM_INV) t; GROUP_INV]);
        ALL_TAC] THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0; glinv;
                  glmul] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:num`; `pl:num->A->real`]
    LSKT_TENSOR_ENUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN EXPAND_TAC "hj" THEN
  REWRITE_TAC[cbd_real_gl2c_conv] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_K3_BC_TENSOR, with the associativity of the convolution on GL2(C)      *)
(* (CR_GL2C_CONV_ASSOC); and the form for the named partner when the chosen  *)
(* constant is positive (the statement LS_K3_TENSOR follows with             *)
(* LS_K3_SCALE).                                                             *)
(* ------------------------------------------------------------------------- *)

let LS_K3_BC_TENSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (iota:B->(A->complex)->complex) m.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     arch_algebra_embedding (k,l) h iota /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m
     ==> ?c. &0 < c /\
             !a f ws.
                (!w. w IN infinite_places l
                     ==> smooth_compact_gl2c (f w) /\
                         cbd_real_u2_bi_invariant (f w)) /\
                (!v. v IN infinite_places k
                     ==> set_of_list (ws v) = places_above (k,l) h v /\
                         PAIRWISE (\w w'. ~(w = w')) (ws v))
                ==> cbd_split_arch_bc (k,l) h sg iota a
                      (cbd_arch_pure_tensor l f) =
                    (\x. Cx(a * c) *
                         cbd_arch_pure_tensor k
                           (\v. ITLIST
                                  (\w acc. cbd_real_gl2c_conv m (f w) acc)
                                  (TL (ws v)) (f (HD (ws v))))
                           x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  MATCH_MP_TAC LSKT_K3_BC_TENSOR_COND THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LSKT_TENSOR_CONV THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LSKT_GL2C_CONV_COMM THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CR_GL2C_CONV_ASSOC THEN
    ASM_REWRITE_TAC[]]);;

let LSKT_K3_TENSOR_SCALE = prove
 (`!(k:A ring) (l:B ring) h sg mu.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mu /\
     &0 < cbd_split_arch_scale (k,l) h sg
            (@iota. arch_algebra_embedding (k,l) h iota)
     ==> ?c. &0 < c /\
             !f ws.
                (!w. w IN infinite_places l
                     ==> smooth_compact_gl2c (f w) /\
                         cbd_real_u2_bi_invariant (f w)) /\
                (!v. v IN infinite_places k
                     ==> set_of_list (ws v) = places_above (k,l) h v /\
                         PAIRWISE (\w w'. ~(w = w')) (ws v))
                ==> cbd_split_arch_partner (k,l) h sg
                      (cbd_arch_pure_tensor l f) =
                    (\x. Cx c *
                         cbd_arch_pure_tensor k
                           (\v. ITLIST
                                  (\w acc. cbd_real_gl2c_conv mu (f w) acc)
                                  (TL (ws v)) (f (HD (ws v))))
                           x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `@iota:B->(A->complex)->complex.
        arch_algebra_embedding (k:A ring,l:B ring) h iota`;
    `mu:(complex^2^2)measure_space`] LS_K3_BC_TENSOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `cbd_split_arch_scale (k:A ring,l:B ring) h sg
      (@iota. arch_algebra_embedding (k,l) h iota) * c0` THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN REWRITE_TAC[cbd_split_arch_partner] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_tensors_saved_interface;;
type_invention_error := cbd_split_tensors_saved_tie;;
