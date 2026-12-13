(* ========================================================================= *)
(* Functions on a finite product of finite sets as tensors of functions on   *)
(* the factors, and lattices with their reductions under such products.      *)
(* General algebra over any ring or field.                                   *)
(*                                                                           *)
(* The functions on a set s with values in a ring r form the module          *)
(* product_module s (\x. ring_module r). For a family t of sets over an      *)
(* index set k and a family y of functions,                                  *)
(*   function_tensor r k t y    is the function x |-> the product over i in  *)
(*       k of y i (x i) on cartesian_product k t (a pure tensor);            *)
(*   function_pairing r s l f   is the sum over x in s of l x * f x;         *)
(*   function_box r k t w       is the set of the functions on the product   *)
(*       all of whose partial functions in the coordinate i lie in w i.      *)
(* The pairing of two pure tensors is the product of the pairings            *)
(* (FUNCTION_TENSOR_PAIRING), and a pure tensor is multilinear               *)
(* (FUNCTION_TENSOR_EXPAND).                                                 *)
(*                                                                           *)
(* function_dual_system r s w b l: b is a finite subset of the submodule w   *)
(* of the functions on the finite set s, and the functions l c, c in b, are  *)
(* dual to b and expand every f in w as the sum of the <l c,f> c. Over a     *)
(* field every finite basis of a submodule has such a family                 *)
(* (FUNCTION_BASIS_DUAL_SYSTEM). If every w i has a dual system, the pure    *)
(* tensors of the families y in cartesian_product k b are a basis of the     *)
(* box (FUNCTION_BOX_BASIS), with the dual tensors as coordinates            *)
(* (FUNCTION_BOX_EXPANSION); the functions of the box whose coordinates lie  *)
(* in a subring os (function_box_lattice) are a lattice with the same basis  *)
(* over os (FUNCTION_BOX_LATTICE_BASIS).                                     *)
(*                                                                           *)
(* function_dual_quotient r s w v b l zr: v and w are submodules of the      *)
(* functions on s, v inside w, the functions zr c, c in b, lie in w, the     *)
(* functions l c are dual to them and vanish on v, and an element of w on    *)
(* which all l c vanish lies in v (so the zr c are a basis of w modulo v).   *)
(* function_tensor_span r k t w is the span of the pure tensors with all     *)
(* factors in w i, function_tensor_subspan r k t w v the span of those with  *)
(* one factor in v i; function_tensor_quotient is the quotient and           *)
(* function_tensor_class the class of a function in it.                      *)
(*                                                                           *)
(* Reductions. Let os be a subring of r with a homomorphism pl onto a ring   *)
(* kf whose kernel is principal. function_tensor_reduction sends ph to the   *)
(* sum over y of pl(coordinate of ph at y) times the tensor of the zr i (y   *)
(* i). On the lattice of the box it is additive and semilinear over pl, its  *)
(* class is onto the quotient with kernel the multiples by the kernel of pl  *)
(* (FUNCTION_TENSOR_REDUCTION_QUOTIENT), and it sends a pure tensor of       *)
(* lattice elements to the class of the pure tensor of representatives of    *)
(* their reductions (FUNCTION_TENSOR_REDUCTION_CLASS). The last section      *)
(* derives a dual system and a dual quotient from a lattice with a basis     *)
(* and a semilinear map onto a quotient of two submodules whose kernel is    *)
(* the multiples by the kernel of pl (FUNCTION_LATTICE_REDUCTION_DUAL).      *)
(* ========================================================================= *)

let mg_s_tensor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := mg_s_tensor_saved_tie;;

let mg_s_tensor_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let function_pairing = new_definition
 `function_pairing (r:A ring) (s:X->bool) (l:X->A) (f:X->A) =
        ring_sum r s (\x. ring_mul r (l x) (f x))`;;

let function_tensor = new_definition
 `function_tensor (r:A ring) (k:I->bool) (t:I->X->bool) (y:I->X->A) =
        RESTRICTION (cartesian_product k t)
                    (\x. ring_product r k (\i. y i (x i)))`;;

let function_box = new_definition
 `function_box (r:A ring) (k:I->bool) (t:I->X->bool)
               (w:I->(X->A)->bool) =
        {ph | ph IN group_carrier
                     (FST(product_module (cartesian_product k t)
                            (\x:I->X. ring_module r))) /\
              !i x. i IN k /\ x IN cartesian_product k t
                    ==> RESTRICTION (t i)
                          (\p. ph (\j. if j = i then p else x j)) IN w i}`;;

let function_dual_system = new_definition
 `function_dual_system (r:A ring) (s:X->bool) w b l <=>
        FINITE s /\ FINITE b /\
        submodule r (product_module s (\x:X. ring_module r)) w /\
        b SUBSET w /\
        (!c. c IN b
             ==> l c IN group_carrier
                         (FST(product_module s (\x:X. ring_module r)))) /\
        (!c c'. c IN b /\ c' IN b
                ==> function_pairing r s (l c) c' =
                    if c = c' then ring_1 r else ring_0 r) /\
        (!f x. f IN w /\ x IN s
               ==> f x = ring_sum r b
                           (\c. ring_mul r (function_pairing r s (l c) f)
                                           (c x)))`;;

let function_dual_quotient = new_definition
 `function_dual_quotient (r:A ring) (s:X->bool) w v (b:J->bool) l zr <=>
        FINITE s /\ FINITE b /\
        submodule r (product_module s (\x:X. ring_module r)) w /\
        submodule r (product_module s (\x:X. ring_module r)) v /\
        v SUBSET w /\
        (!c. c IN b
             ==> l c IN group_carrier
                         (FST(product_module s (\x:X. ring_module r))) /\
                 zr c IN w) /\
        (!c c'. c IN b /\ c' IN b
                ==> function_pairing r s (l c) (zr c') =
                    if c = c' then ring_1 r else ring_0 r) /\
        (!a c. a IN v /\ c IN b
               ==> function_pairing r s (l c) a = ring_0 r) /\
        (!a. a IN w /\
             (!c. c IN b ==> function_pairing r s (l c) a = ring_0 r)
             ==> a IN v)`;;

let function_box_lattice = new_definition
 `function_box_lattice (r:A ring) os (k:I->bool) (t:I->X->bool) w
                       (b:I->(X->A)->bool) l =
        {ph | ph IN function_box r k t w /\
              !y. y IN cartesian_product k b
                  ==> function_pairing r (cartesian_product k t)
                        (function_tensor r k t (\i. l i (y i))) ph IN os}`;;

let function_tensor_reduction = new_definition
 `function_tensor_reduction (r:A ring) (kf:K ring) (pl:A->K) (k:I->bool)
        (t:I->X->bool) (t':I->Y->bool) (b:I->(X->A)->bool) l zr ph =
        RESTRICTION (cartesian_product k t')
          (\s. ring_sum kf (cartesian_product k b)
                 (\y. ring_mul kf
                       (pl (function_pairing r (cartesian_product k t)
                              (function_tensor r k t (\i. l i (y i))) ph))
                       (function_tensor kf k t' (\i. zr i (y i)) s)))`;;

let function_tensor_span = new_definition
 `function_tensor_span (r:A ring) (k:I->bool) (t:I->X->bool) w =
        module_span r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r))
          {function_tensor r k t z | z | !i. i IN k ==> z i IN w i}`;;

let function_tensor_subspan = new_definition
 `function_tensor_subspan (r:A ring) (k:I->bool) (t:I->X->bool) w v =
        module_span r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r))
          {function_tensor r k t z | z |
           (!i. i IN k ==> z i IN w i) /\ ?i. i IN k /\ z i IN v i}`;;

let function_tensor_quotient = new_definition
 `function_tensor_quotient (r:A ring) (k:I->bool) (t:I->X->bool) w v =
        quotient_module
          (subgroup_generated
            (FST(product_module (cartesian_product k t)
                   (\x:I->X. ring_module r)))
            (function_tensor_span r k t w),
           SND(product_module (cartesian_product k t)
                 (\x:I->X. ring_module r)))
          (function_tensor_subspan r k t w v)`;;

let function_tensor_class = new_definition
 `function_tensor_class (r:A ring) (k:I->bool) (t:I->X->bool) w v =
        right_coset
          (subgroup_generated
            (FST(product_module (cartesian_product k t)
                   (\x:I->X. ring_module r)))
            (function_tensor_span r k t w))
          (function_tensor_subspan r k t w v)`;;


(* ------------------------------------------------------------------------- *)
(* The module of the functions on a set with values in a ring: carrier,      *)
(* operations, finite sums, and the functionals as pairings.                 *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_MODULE = prove
 (`!(r:A ring) (s:X->bool).
        module r (product_module s (\x:X. ring_module r))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
  REWRITE_TAC[MODULE_RING_MODULE]);;

let FUNCTION_MODULE_GROUP = prove
 (`!(r:A ring) (s:X->bool).
        FST(product_module s (\x:X. ring_module r)) =
        product_group s (\x. ring_additive_group r)`,
  REWRITE_TAC[product_module; ring_module; FST]);;

let FUNCTION_MODULE_CARRIER = prove
 (`!(r:A ring) (s:X->bool) f.
        f IN group_carrier(FST(product_module s (\x:X. ring_module r))) <=>
        EXTENSIONAL s f /\ (!x. x IN s ==> f x IN ring_carrier r)`,
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; FST;
              RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT]);;

let FUNCTION_MODULE_OPERATIONS = prove
 (`(!(r:A ring) (s:X->bool).
        group_id(FST(product_module s (\x:X. ring_module r))) =
        RESTRICTION s (\x. ring_0 r)) /\
   (!(r:A ring) (s:X->bool) f.
        group_inv(FST(product_module s (\x:X. ring_module r))) f =
        RESTRICTION s (\x. ring_neg r (f x))) /\
   (!(r:A ring) (s:X->bool) f h.
        group_mul(FST(product_module s (\x:X. ring_module r))) f h =
        RESTRICTION s (\x. ring_add r (f x) (h x))) /\
   (!(r:A ring) (s:X->bool) c f.
        SND(product_module s (\x:X. ring_module r)) c f =
        RESTRICTION s (\x. ring_mul r c (f x)))`,
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; FST; SND;
              RING_ADDITIVE_GROUP]);;

let FUNCTION_MODULE_RESTRICTION = prove
 (`!(r:A ring) (s:X->bool) f.
        (!x. x IN s ==> f x IN ring_carrier r)
        ==> RESTRICTION s f IN
            group_carrier(FST(product_module s (\x:X. ring_module r)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUNCTION_MODULE_CARRIER;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let FUNCTION_MODULE_EQ = prove
 (`!(r:A ring) (s:X->bool) f h.
        f IN group_carrier(FST(product_module s (\x:X. ring_module r))) /\
        h IN group_carrier(FST(product_module s (\x:X. ring_module r))) /\
        (!x. x IN s ==> f x = h x)
        ==> f = h`,
  REWRITE_TAC[FUNCTION_MODULE_CARRIER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `s:X->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN]);;

let FUNCTION_MODULE_DIV = prove
 (`!(r:A ring) (s:X->bool) f h.
        group_div (FST(product_module s (\x:X. ring_module r))) f h =
        RESTRICTION s (\x. ring_sub r (f x) (h x))`,
  REWRITE_TAC[group_div; FUNCTION_MODULE_OPERATIONS;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; ring_sub]);;

let FUNCTION_MODULE_SUM = prove
 (`!(r:A ring) (s:X->bool) (u:J->bool) (c:J->A) (h:J->X->A).
        FINITE u /\
        (!j. j IN u
             ==> c j IN ring_carrier r /\
                 h j IN group_carrier
                         (FST(product_module s (\x:X. ring_module r))))
        ==> group_sum (FST(product_module s (\x:X. ring_module r))) u
              (\j. SND(product_module s (\x:X. ring_module r)) (c j) (h j)) =
            RESTRICTION s
              (\x. ring_sum r u (\j. ring_mul r (c j) (h j x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j x. j IN u /\ x IN s ==> (h:J->X->A) j x IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FUNCTION_MODULE_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:X->bool`] THEN
  REWRITE_TAC[GROUP_SUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  REWRITE_TAC[FUNCTION_MODULE_OPERATIONS; FUNCTION_MODULE_GROUP] THEN
  MP_TAC(ISPECL
   [`s:X->bool`; `\x:X. ring_additive_group (r:A ring)`; `u:J->bool`;
    `\j:J. RESTRICTION (s:X->bool)
             (\x. ring_mul (r:A ring) (c j) (h j x))`;
    `x:X`] GROUP_SUM_PRODUCT_GROUP_COMPONENT) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:J` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM FUNCTION_MODULE_GROUP] THEN
    MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
    X_GEN_TAC `z:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION]);;

let FUNCTION_PAIRING_FUNCTIONAL = prove
 (`!(r:A ring) (s:X->bool) l.
        FINITE s /\ (!x. x IN s ==> l x IN ring_carrier r)
        ==> module_homomorphism r
              (product_module s (\x:X. ring_module r),ring_module r)
              (function_pairing r s l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND;
              GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE; FUNCTION_MODULE_OPERATIONS;
              FUNCTION_MODULE_CARRIER; function_pairing; RING_SUM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:X->A`; `h:X->A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) s (\x:X. ring_add r (ring_mul r (l x) (f x))
                                            (ring_mul r (l x) (h x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_ADD_LDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[RING_MUL]];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:X->A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) s (\x:X. ring_mul r a (ring_mul r (l x) (f x)))`
    THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) a b c.
            ring_mul r b (ring_mul r a c) =
            ring_mul r a (ring_mul r b c)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]]]);;

let FUNCTION_PAIRING_SUM = prove
 (`!(r:A ring) (s:X->bool) (u:J->bool) l (c:J->A) (h:J->X->A).
        FINITE s /\ FINITE u /\
        (!x. x IN s ==> l x IN ring_carrier r) /\
        (!j. j IN u ==> c j IN ring_carrier r) /\
        (!j x. j IN u /\ x IN s ==> h j x IN ring_carrier r)
        ==> function_pairing r s l
              (RESTRICTION s
                (\x. ring_sum r u (\j. ring_mul r (c j) (h j x)))) =
            ring_sum r u
              (\j. ring_mul r (c j) (function_pairing r s l (h j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[function_pairing] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) s
     (\x:X. ring_sum r u
             (\j:J. ring_mul r (c j) (ring_mul r (l x) (h j x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r u
       (\j:J. ring_mul r (l x) (ring_mul r (c j) ((h:J->X->A) j x)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) a b c.
            ring_mul r b (ring_mul r a c) =
            ring_mul r a (ring_mul r b c)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_LMUL THEN
  ASM_SIMP_TAC[RING_MUL]);;

let FUNCTION_FUNCTIONAL_PAIRING = prove
 (`!(r:A ring) (s:X->bool) fn.
        FINITE s /\
        module_homomorphism r
          (product_module s (\x:X. ring_module r),ring_module r) fn
        ==> ?l. l IN group_carrier
                      (FST(product_module s (\x:X. ring_module r))) /\
                !f. f IN group_carrier
                          (FST(product_module s (\x:X. ring_module r)))
                    ==> fn f = function_pairing r s l f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `dl = \z:X. RESTRICTION s
                (\x:X. if z = x then ring_1 r else ring_0 (r:A ring))` THEN
  SUBGOAL_THEN
   `!z:X. (dl:X->X->A) z IN
          group_carrier(FST(product_module s (\x:X. ring_module (r:A ring))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "dl" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (FST(product_module s (\x:X. ring_module (r:A ring))))
        ==> (fn:(X->A)->A) f IN ring_carrier r`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION s (\z:X. (fn:(X->A)->A) (dl z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:X->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:X. x IN s ==> (f:X->A) x IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[FUNCTION_MODULE_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f = group_sum (FST(product_module s (\x:X. ring_module (r:A ring)))) s
         (\z. SND(product_module s (\x:X. ring_module r)) (f z)
                 ((dl:X->X->A) z))`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:X->bool`; `s:X->bool`; `f:X->A`; `dl:X->X->A`]
     FUNCTION_MODULE_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:X->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    EXPAND_TAC "dl" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r s (\j:X. if j = x then (f:X->A) x else ring_0 r)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `j:X = x` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(product_module s (\x:X. ring_module (r:A ring)))`;
    `ring_additive_group (r:A ring)`; `fn:(X->A)->A`; `s:X->bool`;
    `\z:X. SND(product_module s (\x:X. ring_module (r:A ring))) (f z)
              ((dl:X->X->A) z)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FUNCTION_MODULE_GROUP; ABELIAN_PRODUCT_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:X->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      REWRITE_TAC[FUNCTION_MODULE_OPERATIONS] THEN
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[FUNCTION_MODULE_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; function_pairing; o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[]);;

let FUNCTION_FUNCTIONAL_EXTEND = prove
 (`!(r:A ring) (s:X->bool) w fn.
        field r /\ FINITE s /\
        submodule r (product_module s (\x:X. ring_module r)) w /\
        module_homomorphism r
          ((subgroup_generated
             (FST(product_module s (\x:X. ring_module r))) w,
            SND(product_module s (\x:X. ring_module r))),
           ring_module r) fn
        ==> ?l. l IN group_carrier
                      (FST(product_module s (\x:X. ring_module r))) /\
                !f. f IN w ==> fn f = function_pairing r s l f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `product_module s (\x:X. ring_module (r:A ring))`;
    `w:(X->A)->bool`; `fn:(X->A)->A`]
   MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE) THEN
  ASM_REWRITE_TAC[FUNCTION_MODULE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
    MATCH_MP_TAC FINITE_FREE_MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITE_FREE_MODULE_RING_MODULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(X->A)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:X->bool`; `m:(X->A)->A`]
    FUNCTION_FUNCTIONAL_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `l:X->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:X->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `f IN group_carrier(FST(product_module s (\x:X. ring_module (r:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (r:A ring) (product_module s (\x:X. ring_module r)) w` THEN
    REWRITE_TAC[SUBMODULE_GEN; subgroup_of] THEN ASM SET_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Spans: induction, functionals that vanish on generators, and a criterion  *)
(* for a finite family with dual functionals to be a basis of a submodule,   *)
(* also over a smaller ring of scalars.                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_INDUCT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) s P.
        (!x. x IN s /\ x IN group_carrier G ==> P x) /\
        P(group_id G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ P x /\ P y
               ==> P(group_mul G x y)) /\
        (!x. x IN group_carrier G /\ P x ==> P(group_inv G x)) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G /\ P x
               ==> e a x IN group_carrier G /\ P(e a x))
        ==> !x. x IN module_span r (G,e) s ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
    `{x:B | x IN group_carrier G /\ P x}`] MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM; IN_INTER] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN ASM_MESON_TAC[]);;

let MODULE_HOMOMORPHISM_ZERO_ON_SPAN = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) fn s.
        module r (G,e) /\
        module_homomorphism r ((G,e),ring_module r) fn /\
        (!x. x IN s /\ x IN group_carrier G ==> fn x = ring_0 r)
        ==> !x. x IN module_span r (G,e) s ==> fn x = ring_0 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND; FST; SND] THEN
  REWRITE_TAC[module_def; group_homomorphism; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INDUCT THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_NEG_0; RING_ADD_LZERO; RING_0; RING_MUL_RZERO]);;

let MODULE_DUAL_FAMILY_COEFFICIENT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (u:J->bool) h cf t c i.
        module r (G,e) /\ ~(ring_1 r = ring_0 r) /\
        (!j. j IN u ==> h j IN group_carrier G) /\
        (!j. j IN u
             ==> module_homomorphism r ((G,e),ring_module r) (cf j)) /\
        (!i j. i IN u /\ j IN u
               ==> cf i (h j) = if i = j then ring_1 r else ring_0 r) /\
        FINITE t /\ t SUBSET IMAGE h u /\
        (!x. x IN t ==> c x IN ring_carrier r) /\ i IN u /\ h i IN t
        ==> cf i (group_sum G t (\x. e (c x) x)) = c (h i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((G:B group,e:A->B->B),(ring_additive_group r,ring_mul r))
     ((cf:J->B->A) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM ring_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:J. i IN u /\ j IN u /\ (h:J->B) i = h j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i1:J`; `j1:J`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i1:J = j1` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`i1:J`; `j1:J`] th) THEN
      MP_TAC(SPECL [`i1:J`; `i1:J`] th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `ring_additive_group (r:A ring)`;
    `ring_mul (r:A ring)`; `(cf:J->B->A) i`; `t:B->bool`; `c:B->A`]
   MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r t
     (\y:B. if y = (h:J->B) i then (c:B->A) (h i) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `?j:J. j IN u /\ y = (h:J->B) j` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `j:J = i` THENL
     [ASM_SIMP_TAC[RING_MUL_RID];
      SUBGOAL_THEN `~((h:J->B) j = h i) /\ ~(i:J = j)` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]]];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let MODULE_BASIS_DUAL_FAMILY = prove
 (`!(r:A ring) (r':A ring) (G:B group) (e:A->B->B) hs (u:J->bool) h cf.
        module r (G,e) /\ ~(ring_1 r = ring_0 r) /\
        ring_carrier r' SUBSET ring_carrier r /\ ring_0 r' = ring_0 r /\
        submodule r' (G,e) hs /\ FINITE u /\
        (!j. j IN u ==> h j IN hs) /\
        (!j. j IN u
             ==> module_homomorphism r ((G,e),ring_module r) (cf j)) /\
        (!i j. i IN u /\ j IN u
               ==> cf i (h j) = if i = j then ring_1 r else ring_0 r) /\
        (!x. x IN hs
             ==> (!j. j IN u ==> cf j x IN ring_carrier r') /\
                 x = group_sum G u (\j. e (cf j x) (h j)))
        ==> module_basis r' (subgroup_generated G hs,e) (IMAGE h u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G (hs:B->bool)) = hs`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `hs SUBSET group_carrier (G:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:J. j IN u ==> (h:J->B) j IN group_carrier G`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[module_basis; module_independent] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `x0:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?i0:J. i0 IN u /\ x0 = (h:J->B) i0` STRIP_ASSUME_TAC
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN t ==> (c:B->A) x IN ring_carrier r`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G t (\x:B. (e:A->B->B) (c x) x) = group_id G`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_sum (subgroup_generated G hs) t (\x:B. (e:A->B->B) (c x) x) =
        group_id G` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN hs` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `u:J->bool`; `h:J->B`;
      `cf:J->B->A`; `t:B->bool`; `c:B->A`; `i0:J`]
     MODULE_DUAL_FAMILY_COEFFICIENT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i0:J` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND; FST] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[module_span] THEN MATCH_MP_TAC INTERS_SUBSET_STRONG THEN
      EXISTS_TAC `hs:B->bool` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; submodule; INTER_SUBSET;
                      CARRIER_SUBGROUP_OF; CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ; SUBSET_REFL];
      REWRITE_TAC[SUBSET; module_span; IN_INTERS; IN_ELIM_THM; submodule] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      X_GEN_TAC `tt:B->bool` THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_sum")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      SUBGOAL_THEN
       `group_sum G u (\j:J. (e:A->B->B) ((cf:J->B->A) j (x:B)) (h j)) =
        group_sum (subgroup_generated G hs) u (\j. e (cf j x) (h j))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `j:J` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[IN_INTER; FUN_IN_IMAGE]]]]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors: the pairing of two of them, the product of deltas,          *)
(* multilinearity, one factor at a time.                                     *)
(* ------------------------------------------------------------------------- *)

let ft_assum s ttac =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = s))
           (concl th)
    then ttac th else failwith "ft_assum");;

let ft_mp ttac th =
  if is_imp(concl th)
  then SUBGOAL_THEN (lhand(concl th)) (fun ath -> ttac(MP th ath))
  else ttac th;;

let ft_use lbl tms ttac = USE_THEN lbl (ft_mp ttac o SPECL tms);;

let FUNCTION_TENSOR_IN_CARRIER = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) y.
        function_tensor r k t y IN
        group_carrier(FST(product_module (cartesian_product k t)
                           (\x:I->X. ring_module r)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[function_tensor] THEN
  MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_PRODUCT]);;

let FUNCTION_TENSOR_EQ = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) y z.
        (!i x. i IN k /\ x IN t i ==> y i x = z i x)
        ==> function_tensor r k t y = function_tensor r k t z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[function_tensor; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:I->X` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]);;

let FUNCTION_TENSOR_PAIRING = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) l y.
        FINITE k /\ (!i. i IN k ==> FINITE(t i)) /\
        (!i x. i IN k /\ x IN t i
               ==> l i x IN ring_carrier r /\ y i x IN ring_carrier r)
        ==> function_pairing r (cartesian_product k t)
              (function_tensor r k t l) (function_tensor r k t y) =
            ring_product r k (\i. function_pairing r (t i) (l i) (y i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[function_pairing; function_tensor] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product k t)
     (\x:I->X. ring_product r k
                (\i. ring_mul r ((l:I->X->A) i (x i)) (y i (x i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:I->X` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_MUL THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
      `\(i:I) (s:X). ring_mul r ((l:I->X->A) i s) (y i s)`]
     RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

let RING_PRODUCT_DELTA_CARTESIAN_PRODUCT = prove
 (`!(r:A ring) (k:I->bool) (t:I->Z->bool) x x'.
        FINITE k /\ x IN cartesian_product k t /\
        x' IN cartesian_product k t
        ==> ring_product r k
              (\i. if x i = x' i then ring_1 r else ring_0 r) =
            if x = x' then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `?i:I. i IN k /\ ~((x:I->Z) i = x' i)` STRIP_ASSUME_TAC
    THENL
     [ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]; ALL_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:I` THEN
    ASM_REWRITE_TAC[]]);;

let FUNCTION_TENSOR_EXPAND = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) (b:I->J->bool) (c:I->J->A)
    (v:I->J->X->A) x.
        FINITE k /\ (!i. i IN k ==> FINITE(b i)) /\
        (!i j. i IN k /\ j IN b i ==> c i j IN ring_carrier r) /\
        (!i j s. i IN k /\ j IN b i /\ s IN t i
                 ==> v i j s IN ring_carrier r) /\
        x IN cartesian_product k t
        ==> function_tensor r k t
              (\i s. ring_sum r (b i) (\j. ring_mul r (c i j) (v i j s)))
              x =
            ring_sum r (cartesian_product k b)
              (\y. ring_mul r (ring_product r k (\i. c i (y i)))
                              (function_tensor r k t (\i. v i (y i)) x))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[function_tensor; RESTRICTION] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_CARTESIAN_PRODUCT]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `b:I->J->bool`;
    `\(i:I) (j:J). ring_mul r ((c:I->J->A) i j)
                              ((v:I->J->X->A) i j ((x:I->X) i))`]
   RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->J` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_PRODUCT_MUL THEN ASM_SIMP_TAC[]);;

let CARTESIAN_PRODUCT_UPDATE = prove
 (`!(k:I->bool) (t:I->X->bool) x i p.
        x IN cartesian_product k t /\ i IN k /\ p IN t i
        ==> (\j. if j = i then p else x j) IN cartesian_product k t`,
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[]);;

let FUNCTION_TENSOR_UPDATE = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) y x i p.
        FINITE k /\ x IN cartesian_product k t /\ i IN k /\ p IN t i /\
        y i p IN ring_carrier r
        ==> function_tensor r k t y (\j. if j = i then p else x j) =
            ring_mul r (y i p)
                       (ring_product r (k DELETE i) (\j. y j (x j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:I->bool`; `t:I->X->bool`; `x:I->X`; `i:I`; `p:X`]
    CARTESIAN_PRODUCT_UPDATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[function_tensor; RESTRICTION] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\j:I. (y:I->X->A) j (if j = i then p else x j)`;
    `k:I->bool`; `i:I`] RING_PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `j:I` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let FUNCTION_SLICE_HOMOMORPHISM = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) i x.
        i IN k /\ x IN cartesian_product k t
        ==> module_homomorphism r
              (product_module (cartesian_product k t)
                 (\x:I->X. ring_module r),
               product_module (t i) (\x:X. ring_module r))
              (\ph. RESTRICTION (t i)
                      (\p. ph (\j. if j = i then p else x j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; FUNCTION_MODULE_OPERATIONS] THEN
  SUBGOAL_THEN
   `!p:X. p IN t (i:I)
          ==> (\j:I. if j = i then p else (x:I->X) j) IN
              cartesian_product k t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_UPDATE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:(I->X)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
    X_GEN_TAC `p:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUNCTION_MODULE_CARRIER]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(I->X)->A`; `ph':(I->X)->A`] THEN
    STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `ph:(I->X)->A`] THEN
    STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

let SUBMODULE_PREIMAGES = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:J->C group#(A->C->C)) (f:J->B->C)
    (w:J->C->bool) u.
        module r M /\
        (!j. j IN u
             ==> module_homomorphism r (M,N j) (f j) /\
                 submodule r (N j) (w j))
        ==> submodule r M
              {x | x IN group_carrier(FST M) /\
                   !j. j IN u ==> f j x IN w j}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[SUBMODULE_GEN; MODULE_HOMOMORPHISM_GEN; FST; SND;
              subgroup_of; group_homomorphism; SUBSET; IN_ELIM_THM;
              module_def] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN ASM_MESON_TAC[]);;

let FUNCTION_BOX_SUBMODULE = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w.
        (!i. i IN k
             ==> submodule r (product_module (t i) (\x:X. ring_module r))
                             (w i))
        ==> submodule r
              (product_module (cartesian_product k t)
                 (\x:I->X. ring_module r))
              (function_box r k t w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `product_module (cartesian_product k t)
       (\x:I->X. ring_module (r:A ring))`;
    `\(i:I,x:I->X). product_module ((t:I->X->bool) i)
                       (\x:X. ring_module (r:A ring))`;
    `\(i:I,x:I->X) (ph:(I->X)->A).
        RESTRICTION ((t:I->X->bool) i)
          (\p:X. ph (\j. if j = i then p else x j))`;
    `\(i:I,x:I->X). (w:I->(X->A)->bool) i`;
    `{(i:I,x:I->X) | i IN k /\ x IN cartesian_product k t}`]
   SUBMODULE_PREIMAGES) THEN
  REWRITE_TAC[FUNCTION_MODULE; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SIMP_TAC[FUNCTION_SLICE_HOMOMORPHISM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[function_box; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let FUNCTION_TENSOR_IN_BOX = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w y.
        FINITE k /\
        (!i. i IN k
             ==> submodule r (product_module (t i) (\x:X. ring_module r))
                             (w i)) /\
        (!i. i IN k ==> y i IN w i)
        ==> function_tensor r k t y IN function_box r k t w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[function_box; IN_ELIM_THM; FUNCTION_TENSOR_IN_CARRIER] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `x:I->X`] THEN STRIP_TAC THEN
  ft_assum "submodule"
   (ft_mp (STRIP_ASSUME_TAC o
           REWRITE_RULE[SUBMODULE_GEN; subgroup_of; SUBSET]) o SPEC `i:I`)
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!p:X. p IN t (i:I) ==> (y:I->X->A) i p IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[FUNCTION_MODULE_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (t (i:I))
      (\p:X. function_tensor r k t (y:I->X->A)
               (\j. if j = i then p else x j)) =
    SND(product_module (t i) (\x:X. ring_module (r:A ring)))
       (ring_product r (k DELETE i) (\j. y j (x j))) (y i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUNCTION_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:X` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `y:I->X->A`; `x:I->X`;
      `i:I`; `p:X`] FUNCTION_TENSOR_UPDATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_PRODUCT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT]]);;

let FUNCTION_DUAL_SYSTEM_FAMILY = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l.
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i))
        ==> (!i. i IN k ==> FINITE(t i)) /\
            (!i. i IN k ==> FINITE(b i)) /\
            (!i. i IN k
                 ==> submodule r (product_module (t i) (\x:X. ring_module r))
                                 (w i)) /\
            (!i c. i IN k /\ c IN b i ==> c IN w i) /\
            (!i f x. i IN k /\ f IN w i /\ x IN t i
                     ==> f x IN ring_carrier r) /\
            (!i c x. i IN k /\ c IN b i /\ x IN t i
                     ==> l i c x IN ring_carrier r) /\
            (!i c c'. i IN k /\ c IN b i /\ c' IN b i
                      ==> function_pairing r (t i) (l i c) c' =
                          if c = c' then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN
  ASM_REWRITE_TAC[function_dual_system; SUBMODULE_GEN; subgroup_of; SUBSET;
                  FUNCTION_MODULE_CARRIER] THEN
  ASM_SMT_TAC[]);;

let RING_COND_01 = prove
 (`!(r:A ring) p. (if p then ring_1 r else ring_0 r) IN ring_carrier r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RING_PRODUCT_SPLIT = prove
 (`!(r:A ring) (k:I->bool) a (f:I->A) h v.
        FINITE k /\ a IN k /\ f a = v /\ v IN ring_carrier r /\
        (!i. i IN k /\ ~(i = a) ==> f i = h i)
        ==> ring_product r k f =
            ring_mul r v (ring_product r (k DELETE a) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:I->A`; `k:I->bool`; `a:I`]
    RING_PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[IN_DELETE]);;

let RING_SUM_DELTA_CONTRACT = prove
 (`!(r:A ring) (s:X->bool) (f:X->A) z v.
        FINITE s /\ z IN s /\ (!x. x IN s ==> f x IN ring_carrier r) /\
        v IN ring_carrier r
        ==> ring_sum r s
              (\x. ring_mul r (f x)
                    (ring_mul r (if x = z then ring_1 r else ring_0 r) v)) =
            ring_mul r (f z) v`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s
     (\x:X. if x = z then ring_mul r ((f:X->A) z) v else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let FUNCTION_DUAL_SYSTEM_KERNEL = prove
 (`!(r:A ring) (s:X->bool) w b l f x.
        function_dual_system r s w b l /\ f IN w /\ x IN s
        ==> ring_sum r s
              (\x'. ring_mul r
                     (ring_sum r b (\c. ring_mul r (c x) (l c x')))
                     (f x')) =
            f x`,
  REWRITE_TAC[function_dual_system] THEN REPEAT STRIP_TAC THEN
  ft_assum "ring_sum"
   (ft_mp (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) o
    SPECL [`f:X->A`; `x:X`]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
        (concl th))) THEN
  SUBGOAL_THEN
   `(!c z. c IN b /\ z IN s ==> (c:X->A) z IN ring_carrier r) /\
    (!c z. c IN b /\ z IN s ==> (l:(X->A)->X->A) c z IN ring_carrier r) /\
    (!z. z IN s ==> (f:X->A) z IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [SUBMODULE_GEN; subgroup_of; SUBSET; FUNCTION_MODULE_CARRIER]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s
     (\x':X. ring_sum r b
       (\c:X->A. ring_mul r (c x) (ring_mul r (l c x') (f x'))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r b
       (\c:X->A. ring_mul r (ring_mul r (c x) (l c z)) ((f:X->A) z))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
  REWRITE_TAC[function_pairing] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r ((c:X->A) x)
      (ring_sum r s (\x':X. ring_mul r (l c x') (f x')))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL];
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The box of a family with reproducing kernels: one coordinate after the    *)
(* other is expanded by its kernel (induction over the set of coordinates    *)
(* already expanded).                                                        *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_BOX_KERNEL_EXPANSION = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w (kn:I->X->X->A) ph.
        FINITE k /\ (!i. i IN k ==> FINITE(t i)) /\
        (!i s s'. i IN k /\ s IN t i /\ s' IN t i
                  ==> kn i s s' IN ring_carrier r) /\
        (!i f s. i IN k /\ f IN w i /\ s IN t i
                 ==> ring_sum r (t i) (\s'. ring_mul r (kn i s s') (f s')) =
                     f s) /\
        ph IN function_box r k t w
        ==> !c. FINITE c
                ==> c SUBSET k
                    ==> !x. x IN cartesian_product k t
                            ==> ph x =
                                ring_sum r (cartesian_product k t)
                                 (\x'. ring_mul r
                                   (ring_product r k
                                     (\i. if i IN c
                                          then kn i (x i) (x' i)
                                          else if x i = x' i
                                               then ring_1 r
                                               else ring_0 r))
                                   (ph x'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 4 cs] THEN
    LABEL_TAC "kw" (CONV_RULE(ONCE_DEPTH_CONV SYM_CONV) (el 3 cs))) THEN
  ft_assum "function_box" (STRIP_ASSUME_TAC o REWRITE_RULE
   [function_box; IN_ELIM_THM; FUNCTION_MODULE_CARRIER]) THEN
  SUBGOAL_THEN `FINITE(cartesian_product k (t:I->X->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_SUBSET] THEN
    X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (cartesian_product k t)
       (\x':I->X. if x' = x then (ph:(I->X)->A) x else ring_0 r)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x':I->X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `x:I->X`;
                   `x':I->X`] RING_PRODUCT_DELTA_CARTESIAN_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `x':I->X = x` THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      SUBGOAL_THEN `~(x:I->X = x')` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `c:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih" o CONV_RULE(ONCE_DEPTH_CONV SYM_CONV)) THEN
  X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:I. i IN k ==> (x:I->X) i IN t i` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:X. s IN t (a:I)
          ==> (\j:I. if j = a then s else (x:I->X) j) IN
              cartesian_product k t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_UPDATE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\j:I. if j = a then (x:I->X) a else x j) = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `rr = \x':I->X. ring_product r (k DELETE (a:I))
          (\i. if i IN c then (kn:I->X->X->A) i ((x:I->X) i) (x' i)
               else if x i = x' i then ring_1 r else ring_0 r)` THEN
  SUBGOAL_THEN `!x':I->X. (rr:(I->X)->A) x' IN ring_carrier r`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "rr" THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x':I->X.
        s IN t (a:I) /\ x' IN cartesian_product k t
        ==> ring_product r k
              (\i. if i IN c
                   then (kn:I->X->X->A) i (if i = a then s else (x:I->X) i)
                                          (x' i)
                   else if (if i = a then s else x i) = x' i
                        then ring_1 r else ring_0 r) =
            ring_mul r (if s = x' a then ring_1 r else ring_0 r) (rr x')`
  (LABEL_TAC "pc") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "rr" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_PRODUCT_SPLIT THEN
    ASM_REWRITE_TAC[RING_COND_01] THEN
    X_GEN_TAC `i:I` THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x':I->X.
        x' IN cartesian_product k t
        ==> ring_product r k
              (\i. if i IN a INSERT c
                   then (kn:I->X->X->A) i ((x:I->X) i) (x' i)
                   else if x i = x' i then ring_1 r else ring_0 r) =
            ring_mul r (kn a (x a) (x' a)) (rr x')`
  (LABEL_TAC "pa") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "rr" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_PRODUCT_SPLIT THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
      X_GEN_TAC `i:I` THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:(I->X)->A) x =
    ring_sum r (t (a:I))
     (\s:X. ring_mul r (kn a ((x:I->X) a) s)
                       (ph (\j. if j = a then s else x j)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `RESTRICTION (t (a:I))
        (\p:X. (ph:(I->X)->A) (\j. if j = a then p else (x:I->X) j))
        (x a)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    ft_use "kw"
     [`a:I`;
      `RESTRICTION (t (a:I))
         (\p:X. (ph:(I->X)->A) (\j. if j = a then p else (x:I->X) j))`;
      `(x:I->X) a`] SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (t (a:I))
     (\s:X. ring_sum r (cartesian_product k t)
       (\x':I->X. ring_mul r (kn a ((x:I->X) a) s)
          (ring_mul r (if s = x' a then ring_1 r else ring_0 r)
                      (ring_mul r (rr x') ((ph:(I->X)->A) x')))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "ih" (MP_TAC o SPEC
     `\j:I. if j = a then (s:X) else (x:I->X) j`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_COND_01];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x':I->X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ft_use "pc" [`s:X`; `x':I->X`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[RING_COND_01];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_COND_01]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x':I->X` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ft_use "pa" [`x':I->X`] SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(t:I->X->bool) a`;
    `\s:X. (kn:I->X->X->A) a ((x:I->X) a) s`; `(x':I->X) a`;
    `ring_mul r ((rr:(I->X)->A) x') ((ph:(I->X)->A) x')`]
   RING_SUM_DELTA_CONTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
      X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Dual systems on the factors: the dual tensors, the expansion of the box   *)
(* along the pure tensors, and the basis of the box.                         *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_PAIRING = prove
 (`!(r:A ring) (s:X->bool) l f. function_pairing r s l f IN ring_carrier r`,
  REWRITE_TAC[function_pairing; RING_SUM]);;

let FUNCTION_PAIRING_SYM = prove
 (`!(r:A ring) (s:X->bool) l f.
        (!x. x IN s ==> l x IN ring_carrier r /\ f x IN ring_carrier r)
        ==> function_pairing r s l f = function_pairing r s f l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[function_pairing] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let FUNCTION_TENSOR_AT = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) y x.
        x IN cartesian_product k t
        ==> function_tensor r k t y x = ring_product r k (\i. y i (x i))`,
  SIMP_TAC[function_tensor; RESTRICTION]);;

let FUNCTION_TENSOR_DUAL = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l y y'.
        FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        y IN cartesian_product k b /\ y' IN cartesian_product k b
        ==> function_pairing r (cartesian_product k t)
              (function_tensor r k t (\i. l i (y i)))
              (function_tensor r k t y') =
            if y = y' then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  SUBGOAL_THEN
   `(!i:I. i IN k ==> (y:I->X->A) i IN b i) /\
    (!i. i IN k ==> (y':I->X->A) i IN b i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN t i ==> (y':I->X->A) i x IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
    `\i:I. (l:I->(X->A)->X->A) i (y i)`; `y':I->X->A`]
   FUNCTION_TENSOR_PAIRING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product (r:A ring) k
     (\i:I. if (y:I->X->A) i = y' i then ring_1 r else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_PRODUCT_DELTA_CARTESIAN_PRODUCT THEN
    EXISTS_TAC `b:I->(X->A)->bool` THEN ASM_REWRITE_TAC[]]);;

let FUNCTION_DUAL_KERNEL_TENSOR = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l x x'.
        FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        x IN cartesian_product k t /\ x' IN cartesian_product k t
        ==> ring_product r k
              (\i. if i IN k
                   then ring_sum r (b i)
                          (\c. ring_mul r (c (x i)) (l i c (x' i)))
                   else if x i = x' i then ring_1 r else ring_0 r) =
            ring_sum r (cartesian_product k b)
              (\y. ring_mul r (function_tensor r k t y x)
                     (function_tensor r k t (\i. l i (y i)) x'))`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  SUBGOAL_THEN
   `(!i:I. i IN k ==> (x:I->X) i IN t i) /\
    (!i. i IN k ==> (x':I->X) i IN t i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. i IN k /\ c IN b i ==> (c:X->A) ((x:I->X) i) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product r k
     (\i:I. ring_sum r (b i)
        (\c:X->A. ring_mul r (c ((x:I->X) i))
                    ((l:I->(X->A)->X->A) i c ((x':I->X) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `b:I->(X->A)->bool`;
    `\(i:I) (c:X->A). ring_mul r (c ((x:I->X) i))
                        ((l:I->(X->A)->X->A) i c ((x':I->X) i))`]
   RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FUNCTION_TENSOR_AT] THEN
  MATCH_MP_TAC RING_PRODUCT_MUL THEN ASM_SIMP_TAC[]);;

let FUNCTION_BOX_EXPANSION = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l ph x.
        FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        ph IN function_box r k t w /\ x IN cartesian_product k t
        ==> ph x =
            ring_sum r (cartesian_product k b)
              (\y. ring_mul r
                    (function_pairing r (cartesian_product k t)
                       (function_tensor r k t (\i. l i (y i))) ph)
                    (function_tensor r k t y x))`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  ft_assum "function_box" (STRIP_ASSUME_TAC o REWRITE_RULE
   [function_box; IN_ELIM_THM; FUNCTION_MODULE_CARRIER]) THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product k (t:I->X->bool)) /\
    FINITE(cartesian_product k (b:I->(X->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
    `\(i:I) (s:X) (s':X).
        ring_sum r (b i)
          (\c:X->A. ring_mul r (c s) ((l:I->(X->A)->X->A) i c s'))`;
    `ph:(I->X)->A`] FUNCTION_BOX_KERNEL_EXPANSION) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:I`; `f:X->A`; `s:X`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUNCTION_DUAL_SYSTEM_KERNEL THEN
    EXISTS_TAC `(w:I->(X->A)->bool) i` THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:I->bool`) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `x:I->X`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `function_pairing r (cartesian_product k t) (ph:(I->X)->A)
      (RESTRICTION (cartesian_product k t)
        (\x':I->X. ring_sum r (cartesian_product k b)
           (\y:I->X->A. ring_mul r (function_tensor r k t y x)
                         (function_tensor r k t (\i. l i (y i)) x'))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[function_pairing] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `x':I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
      `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `x:I->X`; `x':I->X`]
     FUNCTION_DUAL_KERNEL_TENSOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartesian_product k (t:I->X->bool)`;
    `cartesian_product k (b:I->(X->A)->bool)`; `ph:(I->X)->A`;
    `\y:I->X->A. function_tensor r k t y (x:I->X):A`;
    `\y:I->X->A. function_tensor r k t
                  (\i. (l:I->(X->A)->X->A) i (y i))`]
   FUNCTION_PAIRING_SUM) THEN
  ASM_SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r
     (function_pairing r (cartesian_product k t) (ph:(I->X)->A)
        (function_tensor r k t (\i. l i ((y:I->X->A) i))))
     (ring_product r k (\i. y i ((x:I->X) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN
    REWRITE_TAC[FUNCTION_PAIRING; RING_PRODUCT];
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC FUNCTION_PAIRING_SYM THEN
    ASM_SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT]]);;

let FUNCTION_BOX_BASIS = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l.
        field r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i))
        ==> module_basis r
              (subgroup_generated
                (FST(product_module (cartesian_product k t)
                       (\x:I->X. ring_module r)))
                (function_box r k t w),
               SND(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)))
              (IMAGE (function_tensor r k t) (cartesian_product k b))`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`;
    `FST(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `function_box r k t (w:I->(X->A)->bool)`;
    `cartesian_product k (b:I->(X->A)->bool)`;
    `function_tensor (r:A ring) k (t:I->X->bool)`;
    `\y:I->X->A. function_pairing r (cartesian_product k t)
       (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))`]
   MODULE_BASIS_DUAL_FAMILY) THEN
  REWRITE_TAC[PAIR; SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FUNCTION_MODULE; FIELD_NONTRIVIAL; FUNCTION_BOX_SUBMODULE;
               FINITE_CARTESIAN_PRODUCT_FINITE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:I->X->A` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN MATCH_MP_TAC FUNCTION_TENSOR_IN_BOX THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC FUNCTION_PAIRING_FUNCTIONAL THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FUNCTION_TENSOR_AT;
                 RING_PRODUCT];
    MAP_EVERY X_GEN_TAC [`y:I->X->A`; `y':I->X->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUNCTION_TENSOR_DUAL THEN
    MAP_EVERY EXISTS_TAC [`w:I->(X->A)->bool`; `b:I->(X->A)->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `ph:(I->X)->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUNCTION_PAIRING] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FUNCTION_MODULE_SUM o rand o snd)
    THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FUNCTION_TENSOR_IN_CARRIER;
                 FUNCTION_PAIRING] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `cartesian_product k (t:I->X->bool)`]
    THEN REPEAT CONJ_TAC THENL
     [ft_assum "function_box" MP_TAC THEN
      SIMP_TAC[function_box; IN_ELIM_THM];
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
      X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC FUNCTION_BOX_EXPANSION THEN
      EXISTS_TAC `w:I->(X->A)->bool` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of the box over a subring: the functions of the box whose     *)
(* coordinates along the pure tensors lie in the subring.                    *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_TENSOR_FUNCTIONAL = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) z.
        FINITE k /\ (!i. i IN k ==> FINITE(t i))
        ==> module_homomorphism r
              (product_module (cartesian_product k t)
                 (\x:I->X. ring_module r),ring_module r)
              (function_pairing r (cartesian_product k t)
                 (function_tensor r k t z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FUNCTION_PAIRING_FUNCTIONAL THEN
  ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FUNCTION_TENSOR_AT;
               RING_PRODUCT]);;

let FUNCTION_BOX_EXPANSION_SUM = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w b l ph.
        FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        ph IN function_box r k t w
        ==> ph =
            group_sum
              (FST(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)))
              (cartesian_product k b)
              (\y. SND(product_module (cartesian_product k t)
                         (\x:I->X. ring_module r))
                      (function_pairing r (cartesian_product k t)
                         (function_tensor r k t (\i. l i (y i))) ph)
                      (function_tensor r k t y))`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FUNCTION_MODULE_SUM o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FUNCTION_TENSOR_IN_CARRIER;
               FUNCTION_PAIRING] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `cartesian_product k (t:I->X->bool)`]
  THEN REPEAT CONJ_TAC THENL
   [ft_assum "function_box" MP_TAC THEN
    SIMP_TAC[function_box; IN_ELIM_THM];
    MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
    X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC FUNCTION_BOX_EXPANSION THEN
    EXISTS_TAC `w:I->(X->A)->bool` THEN ASM_REWRITE_TAC[]]);;

let FUNCTION_BOX_LATTICE_COMBINATION = prove
 (`!(r:A ring) os (k:I->bool) (t:I->X->bool) w b l d.
        os subring_of r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!y. y IN cartesian_product k b ==> d y IN os)
        ==> RESTRICTION (cartesian_product k t)
              (\x. ring_sum r (cartesian_product k b)
                     (\y. ring_mul r (d y) (function_tensor r k t y x)))
            IN function_box_lattice r os k t w b l /\
            !y. y IN cartesian_product k b
                ==> function_pairing r (cartesian_product k t)
                      (function_tensor r k t (\i. l i (y i)))
                      (RESTRICTION (cartesian_product k t)
                        (\x. ring_sum r (cartesian_product k b)
                               (\y. ring_mul r (d y)
                                      (function_tensor r k t y x)))) =
                    d y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product k (t:I->X->bool)) /\
    FINITE(cartesian_product k (b:I->(X->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cartesian_product k b
        ==> (d:(I->X->A)->A) y IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `y0:I->X->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `cartesian_product k (t:I->X->bool)`;
      `cartesian_product k (b:I->(X->A)->bool)`;
      `function_tensor r k t (\i:I. (l:I->(X->A)->X->A) i (y0 i))`;
      `d:(I->X->A)->A`; `function_tensor (r:A ring) k (t:I->X->bool)`]
     FUNCTION_PAIRING_SUM) THEN
    ASM_SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (cartesian_product k b)
       (\y:I->X->A. if y = y0 then (d:(I->X->A)->A) y0 else ring_0 r)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
      `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `y0:I->X->A`;
      `y:I->X->A`] FUNCTION_TENSOR_DUAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `y:I->X->A = y0` THENL
     [ASM_SIMP_TAC[RING_MUL_RID];
      SUBGOAL_THEN `~(y0:I->X->A = y)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]]];
    DISCH_TAC] THEN
  REWRITE_TAC[function_box_lattice; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartesian_product k (t:I->X->bool)`;
    `cartesian_product k (b:I->(X->A)->bool)`; `d:(I->X->A)->A`;
    `function_tensor (r:A ring) k (t:I->X->bool)`] FUNCTION_MODULE_SUM) THEN
  ASM_SIMP_TAC[FUNCTION_TENSOR_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  MP_TAC(ISPECL [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
                 `w:I->(X->A)->bool`] FUNCTION_BOX_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:I->X->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FUNCTION_TENSOR_IN_BOX THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]);;

let FUNCTION_BOX_LATTICE_SUBMODULE = prove
 (`!(r:A ring) os (k:I->bool) (t:I->X->bool) w b l.
        os subring_of r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i))
        ==> submodule (subring_generated r os)
              (product_module (cartesian_product k t)
                 (\x:I->X. ring_module r))
              (function_box_lattice r os k t w b l)`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  SUBGOAL_THEN `!a:A. a IN os ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:I->X->A.
      function_pairing r (cartesian_product k t)
        (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))
        (group_id(FST(product_module (cartesian_product k t)
                        (\x:I->X. ring_module (r:A ring))))) = ring_0 r /\
      (!x. x IN group_carrier(FST(product_module (cartesian_product k t)
                                    (\x:I->X. ring_module r)))
           ==> function_pairing r (cartesian_product k t)
                 (function_tensor r k t (\i. l i (y i)))
                 (group_inv(FST(product_module (cartesian_product k t)
                                  (\x:I->X. ring_module r))) x) =
               ring_neg r
                (function_pairing r (cartesian_product k t)
                   (function_tensor r k t (\i. l i (y i))) x)) /\
      (!x x'. x IN group_carrier(FST(product_module (cartesian_product k t)
                                       (\x:I->X. ring_module r))) /\
              x' IN group_carrier(FST(product_module (cartesian_product k t)
                                        (\x:I->X. ring_module r)))
              ==> function_pairing r (cartesian_product k t)
                    (function_tensor r k t (\i. l i (y i)))
                    (group_mul(FST(product_module (cartesian_product k t)
                                     (\x:I->X. ring_module r))) x x') =
                  ring_add r
                   (function_pairing r (cartesian_product k t)
                      (function_tensor r k t (\i. l i (y i))) x)
                   (function_pairing r (cartesian_product k t)
                      (function_tensor r k t (\i. l i (y i))) x')) /\
      (!a x. a IN ring_carrier r /\
             x IN group_carrier(FST(product_module (cartesian_product k t)
                                      (\x:I->X. ring_module r)))
             ==> function_pairing r (cartesian_product k t)
                   (function_tensor r k t (\i. l i (y i)))
                   (SND(product_module (cartesian_product k t)
                          (\x:I->X. ring_module r)) a x) =
                 ring_mul r a
                  (function_pairing r (cartesian_product k t)
                     (function_tensor r k t (\i. l i (y i))) x))`
  (LABEL_TAC "cf") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
      `\i:I. (l:I->(X->A)->X->A) i (y i)`] FUNCTION_TENSOR_FUNCTIONAL) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
             RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
                 `w:I->(X->A)->bool`] FUNCTION_BOX_SUBMODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GEN; subgroup_of; function_box_lattice; SUBSET;
               CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD; IN_SUBRING_NEG;
               IN_SUBRING_MUL] THEN
  ASM_MESON_TAC[IN_SUBRING_0; IN_SUBRING_ADD; IN_SUBRING_NEG;
                IN_SUBRING_MUL]);;

let FUNCTION_BOX_LATTICE_TENSOR = prove
 (`!(r:A ring) os (k:I->bool) (t:I->X->bool) w b l y.
        os subring_of r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> y i IN w i /\
                 !c. c IN b i
                     ==> function_pairing r (t i) (l i c) (y i) IN os)
        ==> function_tensor r k t y IN function_box_lattice r os k t w b l`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  REWRITE_TAC[function_box_lattice; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_TENSOR_IN_BOX THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y0:I->X->A` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN t i ==> (y:I->X->A) i x IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
    `\i:I. (l:I->(X->A)->X->A) i (y0 i)`; `y:I->X->A`]
   FUNCTION_TENSOR_PAIRING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_SIMP_TAC[]);;

let FUNCTION_BOX_LATTICE_BASIS = prove
 (`!(r:A ring) os (k:I->bool) (t:I->X->bool) w b l.
        field r /\ os subring_of r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i))
        ==> module_basis (subring_generated r os)
              (subgroup_generated
                (FST(product_module (cartesian_product k t)
                       (\x:I->X. ring_module r)))
                (function_box_lattice r os k t w b l),
               SND(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)))
              (IMAGE (function_tensor r k t) (cartesian_product k b))`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subring_generated r (os:A->bool)`;
    `FST(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `function_box_lattice r os k t (w:I->(X->A)->bool) b l`;
    `cartesian_product k (b:I->(X->A)->bool)`;
    `function_tensor (r:A ring) k (t:I->X->bool)`;
    `\y:I->X->A. function_pairing r (cartesian_product k t)
       (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))`]
   MODULE_BASIS_DUAL_FAMILY) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FUNCTION_MODULE; FIELD_NONTRIVIAL;
               FUNCTION_BOX_LATTICE_SUBMODULE; FUNCTION_TENSOR_FUNCTIONAL;
               FINITE_CARTESIAN_PRODUCT_FINITE;
               CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[subring_of];
    X_GEN_TAC `y:I->X->A` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN MATCH_MP_TAC FUNCTION_BOX_LATTICE_TENSOR THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    MAP_EVERY X_GEN_TAC [`y:I->X->A`; `y':I->X->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUNCTION_TENSOR_DUAL THEN
    MAP_EVERY EXISTS_TAC [`w:I->(X->A)->bool`; `b:I->(X->A)->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `ph:(I->X)->A` THEN
    REWRITE_TAC[function_box_lattice; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUNCTION_BOX_EXPANSION_SUM THEN
    EXISTS_TAC `w:I->(X->A)->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The span of the pure tensors with factors in given submodules and the     *)
(* span of those with one factor in a smaller submodule: tensors congruent   *)
(* in every factor are congruent modulo the smaller span.                    *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_TENSOR_SPAN_SUBMODULE = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v.
        submodule r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r))
          (function_tensor_span r k t w) /\
        submodule r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r))
          (function_tensor_subspan r k t w v) /\
        function_tensor_subspan r k t w v SUBSET function_tensor_span r k t w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[function_tensor_span; function_tensor_subspan] THEN
  SIMP_TAC[SUBMODULE_MODULE_SPAN; FUNCTION_MODULE] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]);;

let FUNCTION_TENSOR_IN_SPAN = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w z.
        (!i. i IN k ==> z i IN w i)
        ==> function_tensor r k t z IN function_tensor_span r k t w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[function_tensor_span] THEN
  MATCH_MP_TAC MODULE_SPAN_INC_CARRIER THEN
  REWRITE_TAC[FUNCTION_TENSOR_IN_CARRIER; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let FUNCTION_TENSOR_IN_SUBSPAN = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v z.
        (!i. i IN k ==> z i IN w i) /\ (?i. i IN k /\ z i IN v i)
        ==> function_tensor r k t z IN function_tensor_subspan r k t w v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[function_tensor_subspan] THEN
  MATCH_MP_TAC MODULE_SPAN_INC_CARRIER THEN
  REWRITE_TAC[FUNCTION_TENSOR_IN_CARRIER; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let FUNCTION_TENSOR_CONGRUENT = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v z p.
        FINITE k /\
        (!i. i IN k
             ==> submodule r (product_module (t i) (\x:X. ring_module r))
                             (w i) /\
                 submodule r (product_module (t i) (\x:X. ring_module r))
                             (v i) /\
                 v i SUBSET w i) /\
        (!i. i IN k
             ==> z i IN w i /\ p i IN w i /\
                 group_div (FST(product_module (t i) (\x:X. ring_module r)))
                           (z i) (p i) IN v i)
        ==> group_div
              (FST(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)))
              (function_tensor r k t z) (function_tensor r k t p) IN
            function_tensor_subspan r k t w v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
    `v:I->(X->A)->bool`] FUNCTION_TENSOR_SPAN_SUBMODULE) THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `!i:I. i IN k ==> (p:I->X->A) i IN w i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. FINITE c
        ==> c SUBSET k
            ==> !q:I->X->A.
                  (!i. i IN k
                       ==> q i IN w i /\
                           group_div
                            (FST(product_module (t i)
                                   (\x:X. ring_module (r:A ring))))
                            (q i) (p i) IN v i) /\
                  (!i. i IN k /\ ~(i IN c) ==> q i = p i)
                  ==> group_div
                       (FST(product_module (cartesian_product k t)
                              (\x:I->X. ring_module r)))
                       (function_tensor r k t q) (function_tensor r k t p)
                      IN function_tensor_subspan r k t w v`
  (fun th -> MP_TAC(SPEC `k:I->bool` th) THEN
             ASM_REWRITE_TAC[SUBSET_REFL] THEN
             DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
             MESON_TAC[]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_SUBSET] THEN
    X_GEN_TAC `q:I->X->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `function_tensor r k t (q:I->X->A) = function_tensor r k t p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FUNCTION_TENSOR_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[GROUP_DIV_REFL; FUNCTION_TENSOR_IN_CARRIER] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `c:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `q:I->X->A` THEN STRIP_TAC THEN
  ft_assum "submodule"
   (ft_mp (STRIP_ASSUME_TAC o
           REWRITE_RULE[SUBMODULE_GEN; subgroup_of; SUBSET]) o SPEC `a:I`)
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:I->X->A) a IN w a /\ (p:I->X->A) a IN w a /\
    group_div (FST(product_module (t (a:I)) (\x:X. ring_module (r:A ring))))
              (q a) (p a) IN v a`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q1 = \i:I. if i = a then (p:I->X->A) a else q i` THEN
  ABBREV_TAC
   `q2 = \i:I. if i = a
               then group_div
                     (FST(product_module (t a)
                            (\x:X. ring_module (r:A ring))))
                     ((q:I->X->A) a) (p a)
               else q i` THEN
  SUBGOAL_THEN
   `group_div
     (FST(product_module (cartesian_product k t)
            (\x:I->X. ring_module (r:A ring))))
     (function_tensor r k t (q1:I->X->A)) (function_tensor r k t p)
    IN function_tensor_subspan r k t w v`
  ASSUME_TAC THENL
   [USE_THEN "ih" MATCH_MP_TAC THEN EXPAND_TAC "q1" THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `i:I` THEN ASM_CASES_TAC `i:I = a` THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `function_tensor r k t (q2:I->X->A) IN function_tensor_subspan r k t w v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_TENSOR_IN_SUBSPAN THEN EXPAND_TAC "q2" THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:I` THEN ASM_CASES_TAC `i:I = a` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `a:I` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div
     (FST(product_module (cartesian_product k t)
            (\x:I->X. ring_module (r:A ring))))
     (function_tensor r k t (q:I->X->A)) (function_tensor r k t q1) =
    function_tensor r k t q2`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUNCTION_MODULE_DIV] THEN MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `cartesian_product k (t:I->X->bool)`]
    THEN REWRITE_TAC[FUNCTION_TENSOR_IN_CARRIER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      SIMP_TAC[RING_SUB; FUNCTION_TENSOR_AT; RING_PRODUCT];
      ALL_TAC] THEN
    X_GEN_TAC `s:I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(s:I->X) a IN t a` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(q:I->X->A) a ((s:I->X) a) IN ring_carrier r /\
      (p:I->X->A) a (s a) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FUNCTION_MODULE_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[FUNCTION_TENSOR_AT] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `a:I`; `\i:I. (q:I->X->A) i ((s:I->X) i)`;
      `\i:I. (q:I->X->A) i ((s:I->X) i)`; `(q:I->X->A) a ((s:I->X) a)`]
     RING_PRODUCT_SPLIT) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `a:I`; `\i:I. (q1:I->X->A) i ((s:I->X) i)`;
      `\i:I. (q:I->X->A) i ((s:I->X) i)`; `(p:I->X->A) a ((s:I->X) a)`]
     RING_PRODUCT_SPLIT) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `a:I`; `\i:I. (q2:I->X->A) i ((s:I->X) i)`;
      `\i:I. (q:I->X->A) i ((s:I->X) i)`;
      `ring_sub r ((q:I->X->A) a ((s:I->X) a)) (p a (s a))`]
     RING_PRODUCT_SPLIT) THEN
    MAP_EVERY EXPAND_TAC ["q1"; "q2"] THEN
    ASM_SIMP_TAC[FUNCTION_MODULE_DIV; RESTRICTION; RING_SUB] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a b c.
          ring_sub r (ring_mul r a c) (ring_mul r b c) =
          ring_mul r (ring_sub r a b) c`) THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div
     (FST(product_module (cartesian_product k t)
            (\x:I->X. ring_module (r:A ring))))
     (function_tensor r k t (q:I->X->A)) (function_tensor r k t p) =
    group_mul
     (FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)))
     (group_div
       (FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)))
       (function_tensor r k t q) (function_tensor r k t q1))
     (group_div
       (FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)))
       (function_tensor r k t q1) (function_tensor r k t p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `!G x y z:B.
          x IN group_carrier G /\ y IN group_carrier G /\
          z IN group_carrier G
          ==> group_div G x z =
              group_mul G (group_div G x y) (group_div G y z)`) THEN
    REWRITE_TAC[FUNCTION_TENSOR_IN_CARRIER];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Dual quotients on the factors: the dual tensors vanish on the smaller     *)
(* span, and a pure tensor is congruent to its expansion along the tensors   *)
(* of the representatives.                                                   *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_DUAL_QUOTIENT_FAMILY = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v (b:I->J->bool) l zr.
        (!i. i IN k
             ==> function_dual_quotient r (t i) (w i) (v i) (b i) (l i)
                                        (zr i))
        ==> (!i. i IN k ==> FINITE(t i)) /\
            (!i. i IN k ==> FINITE(b i)) /\
            (!i. i IN k
                 ==> submodule r (product_module (t i) (\x:X. ring_module r))
                                 (w i)) /\
            (!i. i IN k
                 ==> submodule r (product_module (t i) (\x:X. ring_module r))
                                 (v i)) /\
            (!i. i IN k ==> v i SUBSET w i) /\
            (!i c x. i IN k /\ c IN b i /\ x IN t i
                     ==> l i c x IN ring_carrier r) /\
            (!i c x. i IN k /\ c IN b i /\ x IN t i
                     ==> zr i c x IN ring_carrier r) /\
            (!i c. i IN k /\ c IN b i ==> zr i c IN w i) /\
            (!i c c'. i IN k /\ c IN b i /\ c' IN b i
                      ==> function_pairing r (t i) (l i c) (zr i c') =
                          if c = c' then ring_1 r else ring_0 r) /\
            (!i a c. i IN k /\ a IN v i /\ c IN b i
                     ==> function_pairing r (t i) (l i c) a = ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN
  ASM_REWRITE_TAC[function_dual_quotient; SUBMODULE_GEN; subgroup_of;
                  SUBSET; FUNCTION_MODULE_CARRIER] THEN
  ASM_SMT_TAC[]);;

let FUNCTION_TENSOR_DUAL_QUOTIENT = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v (b:I->J->bool) l zr y y'.
        FINITE k /\
        (!i. i IN k
             ==> function_dual_quotient r (t i) (w i) (v i) (b i) (l i)
                                        (zr i)) /\
        y IN cartesian_product k b /\ y' IN cartesian_product k b
        ==> function_pairing r (cartesian_product k t)
              (function_tensor r k t (\i. l i (y i)))
              (function_tensor r k t (\i. zr i (y' i))) =
            if y = y' then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  ft_assum "function_dual_quotient"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_QUOTIENT_FAMILY) THEN
  SUBGOAL_THEN
   `(!i:I. i IN k ==> (y:I->J) i IN b i) /\
    (!i. i IN k ==> (y':I->J) i IN b i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
    `\i:I. (l:I->J->X->A) i (y i)`; `\i:I. (zr:I->J->X->A) i (y' i)`]
   FUNCTION_TENSOR_PAIRING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product (r:A ring) k
     (\i:I. if (y:I->J) i = y' i then ring_1 r else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_PRODUCT_DELTA_CARTESIAN_PRODUCT THEN
    EXISTS_TAC `b:I->J->bool` THEN ASM_REWRITE_TAC[]]);;

let FUNCTION_TENSOR_SUBSPAN_PAIRING = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v (b:I->J->bool) l zr y f.
        FINITE k /\
        (!i. i IN k
             ==> function_dual_quotient r (t i) (w i) (v i) (b i) (l i)
                                        (zr i)) /\
        y IN cartesian_product k b /\
        f IN function_tensor_subspan r k t w v
        ==> function_pairing r (cartesian_product k t)
              (function_tensor r k t (\i. l i (y i))) f =
            ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ft_assum "function_dual_quotient"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_QUOTIENT_FAMILY) THEN
  SUBGOAL_THEN `!i:I. i IN k ==> (y:I->J) i IN b i` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  ft_assum "function_tensor_subspan" MP_TAC THEN
  SPEC_TAC(`f:(I->X)->A`,`f:(I->X)->A`) THEN
  REWRITE_TAC[function_tensor_subspan] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `function_pairing r (cartesian_product k t)
       (function_tensor r k t (\i:I. (l:I->J->X->A) i (y i)))`;
    `{function_tensor r k t z | z |
      (!i:I. i IN k ==> z i IN (w:I->(X->A)->bool) i) /\
      ?i. i IN k /\ z i IN (v:I->(X->A)->bool) i}`]
   MODULE_HOMOMORPHISM_ZERO_ON_SPAN) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FUNCTION_MODULE; FUNCTION_TENSOR_FUNCTIONAL] THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:I->X->A` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN t i ==> (z:I->X->A) i x IN ring_carrier r`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [SUBMODULE_GEN; subgroup_of; SUBSET; FUNCTION_MODULE_CARRIER]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
    `\i:I. (l:I->J->X->A) i (y i)`; `z:I->X->A`]
   FUNCTION_TENSOR_PAIRING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i0:I` THEN
  ASM_SIMP_TAC[]);;

let FUNCTION_DUAL_QUOTIENT_PROJECTION = prove
 (`!(r:A ring) (s:X->bool) w v (b:J->bool) l zr z.
        function_dual_quotient r s w v b l zr /\ z IN w
        ==> RESTRICTION s
              (\x. ring_sum r b
                     (\c. ring_mul r (function_pairing r s (l c) z)
                                     (zr c x))) IN w /\
            group_div (FST(product_module s (\x:X. ring_module r))) z
              (RESTRICTION s
                (\x. ring_sum r b
                       (\c. ring_mul r (function_pairing r s (l c) z)
                                       (zr c x)))) IN v`,
  REWRITE_TAC[function_dual_quotient] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `pz = RESTRICTION s
          (\x:X. ring_sum r b
            (\c:J. ring_mul r (function_pairing r s ((l:J->X->A) c) z)
                              ((zr:J->X->A) c x)))` THEN
  SUBGOAL_THEN
   `(!c x. c IN b /\ x IN s ==> (zr:J->X->A) c x IN ring_carrier r) /\
    (!c x. c IN b /\ x IN s ==> (l:J->X->A) c x IN ring_carrier r) /\
    (!c. c IN b
         ==> zr c IN
             group_carrier(FST(product_module s (\x:X. ring_module r)))) /\
    w subgroup_of FST(product_module s (\x:X. ring_module (r:A ring))) /\
    (!a f. a IN ring_carrier r /\ f IN w
           ==> SND(product_module s (\x:X. ring_module r)) a f IN w) /\
    (!f:X->A. f IN w
              ==> f IN group_carrier
                        (FST(product_module s (\x:X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBMODULE_GEN]) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; SUBSET]) THEN
    ASM_MESON_TAC[FUNCTION_MODULE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pz:X->A) IN w` ASSUME_TAC THENL
   [EXPAND_TAC "pz" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:X->bool`; `b:J->bool`;
      `\c:J. function_pairing r s ((l:J->X->A) c) z`; `zr:J->X->A`]
     FUNCTION_MODULE_SUM) THEN
    ASM_SIMP_TAC[FUNCTION_PAIRING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:J` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FUNCTION_PAIRING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c0:J` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:X->bool`; `(l:J->X->A) c0`]
    FUNCTION_PAIRING_FUNCTIONAL) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:X->A`; `pz:X->A`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
  SUBGOAL_THEN
   `function_pairing r s ((l:J->X->A) c0) pz = function_pairing r s (l c0) z`
  SUBST1_TAC THENL
   [ALL_TAC; SIMP_TAC[RING_SUB_REFL; FUNCTION_PAIRING]] THEN
  EXPAND_TAC "pz" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:X->bool`; `b:J->bool`; `(l:J->X->A) c0`;
    `\c:J. function_pairing r s ((l:J->X->A) c) z`; `zr:J->X->A`]
   FUNCTION_PAIRING_SUM) THEN
  ASM_SIMP_TAC[FUNCTION_PAIRING] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r b
     (\c:J. if c = c0 then function_pairing r s ((l:J->X->A) c0) z
            else ring_0 r)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; FUNCTION_PAIRING]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_CASES_TAC `c:J = c0` THENL
   [ASM_SIMP_TAC[RING_MUL_RID; FUNCTION_PAIRING];
    SUBGOAL_THEN `~(c0:J = c)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO; FUNCTION_PAIRING]]]);;

let FUNCTION_TENSOR_SPAN_EXPANSION = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v (b:I->J->bool) l zr z.
        FINITE k /\
        (!i. i IN k
             ==> function_dual_quotient r (t i) (w i) (v i) (b i) (l i)
                                        (zr i)) /\
        (!i. i IN k ==> z i IN w i)
        ==> group_div
              (FST(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)))
              (function_tensor r k t z)
              (RESTRICTION (cartesian_product k t)
                (\s. ring_sum r (cartesian_product k b)
                       (\y. ring_mul r
                              (ring_product r k
                                (\i. function_pairing r (t i) (l i (y i))
                                                      (z i)))
                              (function_tensor r k t (\i. zr i (y i)) s))))
            IN function_tensor_subspan r k t w v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ft_assum "function_dual_quotient"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_QUOTIENT_FAMILY) THEN
  ABBREV_TAC
   `p = \i:I. RESTRICTION ((t:I->X->bool) i)
         (\x:X. ring_sum r (b i)
           (\c:J. ring_mul r
                   (function_pairing r (t i) ((l:I->J->X->A) i c)
                                     ((z:I->X->A) i))
                   ((zr:I->J->X->A) i c x)))` THEN
  SUBGOAL_THEN
   `!i:I. i IN k
          ==> (p:I->X->A) i IN w i /\
              group_div (FST(product_module (t i)
                               (\x:X. ring_module (r:A ring))))
                        ((z:I->X->A) i) (p i) IN v i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN EXPAND_TAC "p" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FUNCTION_DUAL_QUOTIENT_PROJECTION THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (cartesian_product k t)
      (\s:I->X. ring_sum r (cartesian_product k b)
         (\y:I->J. ring_mul r
                    (ring_product r k
                      (\i. function_pairing r (t i) ((l:I->J->X->A) i (y i))
                                            ((z:I->X->A) i)))
                    (function_tensor r k t
                       (\i. (zr:I->J->X->A) i (y i)) s))) =
    function_tensor r k t (p:I->X->A)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FUNCTION_TENSOR_CONGRUENT THEN ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `cartesian_product k (t:I->X->bool)`] THEN
  REWRITE_TAC[FUNCTION_TENSOR_IN_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `s:I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `function_tensor r k t
     (\i x. ring_sum r (b i)
       (\c:J. ring_mul r
               (function_pairing r (t i) ((l:I->J->X->A) i c)
                                 ((z:I->X->A) i))
               ((zr:I->J->X->A) i c x))) (s:I->X)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC FUNCTION_TENSOR_EQ THEN EXPAND_TAC "p" THEN
    SIMP_TAC[RESTRICTION];
    MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `b:I->J->bool`;
      `\(i:I) (c:J). function_pairing r (t i) ((l:I->J->X->A) i c)
                                      ((z:I->X->A) i)`;
      `zr:I->J->X->A`; `s:I->X`] FUNCTION_TENSOR_EXPAND) THEN
    ASM_SIMP_TAC[FUNCTION_PAIRING]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the lattice of the box: the map that sends a function    *)
(* to the combination of the tensors of the representatives with the         *)
(* residues of its coordinates.                                              *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_TENSOR_PAIRING_LINEAR = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) z.
        FINITE k /\ (!i. i IN k ==> FINITE(t i))
        ==> function_pairing r (cartesian_product k t)
              (function_tensor r k t z)
              (group_id(FST(product_module (cartesian_product k t)
                              (\x:I->X. ring_module r)))) = ring_0 r /\
            (!x. x IN group_carrier
                       (FST(product_module (cartesian_product k t)
                              (\x:I->X. ring_module r)))
                 ==> function_pairing r (cartesian_product k t)
                       (function_tensor r k t z)
                       (group_inv(FST(product_module (cartesian_product k t)
                                        (\x:I->X. ring_module r))) x) =
                     ring_neg r
                      (function_pairing r (cartesian_product k t)
                         (function_tensor r k t z) x)) /\
            (!x x'. x IN group_carrier
                          (FST(product_module (cartesian_product k t)
                                 (\x:I->X. ring_module r))) /\
                    x' IN group_carrier
                           (FST(product_module (cartesian_product k t)
                                  (\x:I->X. ring_module r)))
                    ==> function_pairing r (cartesian_product k t)
                          (function_tensor r k t z)
                          (group_mul
                            (FST(product_module (cartesian_product k t)
                                   (\x:I->X. ring_module r))) x x') =
                        ring_add r
                         (function_pairing r (cartesian_product k t)
                            (function_tensor r k t z) x)
                         (function_pairing r (cartesian_product k t)
                            (function_tensor r k t z) x')) /\
            (!a x. a IN ring_carrier r /\
                   x IN group_carrier
                         (FST(product_module (cartesian_product k t)
                                (\x:I->X. ring_module r)))
                   ==> function_pairing r (cartesian_product k t)
                         (function_tensor r k t z)
                         (SND(product_module (cartesian_product k t)
                                (\x:I->X. ring_module r)) a x) =
                       ring_mul r a
                        (function_pairing r (cartesian_product k t)
                           (function_tensor r k t z) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `z:I->X->A`]
    FUNCTION_TENSOR_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
           RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]);;


let FTR_INIT_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  ft_assum "function_dual_quotient"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_QUOTIENT_FAMILY) THEN
  ft_assum "subring_of" (fun sth ->
    ft_assum "ring_homomorphism"
     (STRIP_ASSUME_TAC o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBRING_GENERATED;
                   MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sth] o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET]
     (MATCH_MP SUBRING_OF_IMP_SUBSET sth))) THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product k (t:I->X->bool)) /\
    FINITE(cartesian_product k (t':I->Y->bool)) /\
    FINITE(cartesian_product k (b:I->(X->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:I->bool`; `t:I->X->bool`]
    FUNCTION_TENSOR_PAIRING_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lin");;

let FUNCTION_TENSOR_REDUCTION = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i))
        ==> (!ph. ph IN function_box_lattice r os k t w b l
                  ==> function_tensor_reduction r kf pl k t t' b l zr ph IN
                      function_tensor_span kf k t' sa) /\
            (!ph ph'.
                  ph IN function_box_lattice r os k t w b l /\
                  ph' IN function_box_lattice r os k t w b l
                  ==> function_tensor_reduction r kf pl k t t' b l zr
                        (group_mul
                          (FST(product_module (cartesian_product k t)
                                 (\x:I->X. ring_module r))) ph ph') =
                      group_mul
                        (FST(product_module (cartesian_product k t')
                               (\x:I->Y. ring_module kf)))
                        (function_tensor_reduction r kf pl k t t' b l zr ph)
                        (function_tensor_reduction r kf pl k t t' b l zr
                           ph')) /\
            (!d ph.
                  d IN os /\ ph IN function_box_lattice r os k t w b l
                  ==> function_tensor_reduction r kf pl k t t' b l zr
                        (SND(product_module (cartesian_product k t)
                               (\x:I->X. ring_module r)) d ph) =
                      SND(product_module (cartesian_product k t')
                            (\x:I->Y. ring_module kf)) (pl d)
                        (function_tensor_reduction r kf pl k t t' b l zr
                           ph))`,
  FTR_INIT_TAC THEN
  SUBGOAL_THEN
   `!y s. y IN cartesian_product k (b:I->(X->A)->bool) /\
          s IN cartesian_product k (t':I->Y->bool)
          ==> function_tensor kf k t'
                (\i. (zr:I->(X->A)->Y->K) i (y i)) s IN ring_carrier kf`
  ASSUME_TAC THENL [SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT]; ALL_TAC] THEN
  REWRITE_TAC[function_box_lattice; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:(I->X)->A` THEN STRIP_TAC THEN
    REWRITE_TAC[function_tensor_reduction] THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `cartesian_product k (t':I->Y->bool)`;
      `cartesian_product k (b:I->(X->A)->bool)`;
      `\y:I->X->A. (pl:A->K)
          (function_pairing r (cartesian_product k t)
             (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))
             (ph:(I->X)->A))`;
      `\y:I->X->A. function_tensor kf k (t':I->Y->bool)
                    (\i. (zr:I->(X->A)->Y->K) i (y i))`]
     FUNCTION_MODULE_SUM) THEN
    ASM_SIMP_TAC[FUNCTION_TENSOR_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
      `sb:I->(Y->K)->bool`] FUNCTION_TENSOR_SPAN_SUBMODULE) THEN
    REWRITE_TAC[SUBMODULE_GEN] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:I->X->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FUNCTION_TENSOR_IN_SPAN THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
    MAP_EVERY X_GEN_TAC [`ph:(I->X)->A`; `ph':(I->X)->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ph IN group_carrier(FST(product_module (cartesian_product k t)
                                (\x:I->X. ring_module (r:A ring)))) /\
      ph' IN group_carrier(FST(product_module (cartesian_product k t)
                                 (\x:I->X. ring_module r)))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[function_box; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`kf:K ring`; `cartesian_product k (t':I->Y->bool)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[function_tensor_reduction] THEN
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
      MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[function_tensor_reduction] THEN
      CONJ_TAC THEN MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `s:I->Y` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV)
     [el 2 (CONJUNCTS FUNCTION_MODULE_OPERATIONS)] THEN
    REWRITE_TAC[function_tensor_reduction] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:A`; `ph:(I->X)->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ph IN group_carrier(FST(product_module (cartesian_product k t)
                                (\x:I->X. ring_module (r:A ring))))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[function_box; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`kf:K ring`; `cartesian_product k (t':I->Y->bool)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[function_tensor_reduction] THEN
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN REWRITE_TAC[RING_SUM];
      REWRITE_TAC[FUNCTION_MODULE_OPERATIONS; function_tensor_reduction] THEN
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUM; RESTRICTION];
      ALL_TAC] THEN
    X_GEN_TAC `s:I->Y` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV)
     [el 3 (CONJUNCTS FUNCTION_MODULE_OPERATIONS)] THEN
    REWRITE_TAC[function_tensor_reduction] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]]);;

let RING_PRODUCT_SUBRING_MAP = prove
 (`!(r:A ring) (r':K ring) os (pl:A->K) (k:I->bool) h.
        os subring_of r /\ pl (ring_1 r) = ring_1 r' /\
        (!x y. x IN os /\ y IN os
               ==> pl (ring_mul r x y) = ring_mul r' (pl x) (pl y)) /\
        (!x. x IN os ==> pl x IN ring_carrier r') /\
        FINITE k /\ (!i. i IN k ==> h i IN os)
        ==> pl (ring_product r k h) = ring_product r' k (\i. pl (h i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `!i:I. i IN k ==> (h:I->A) i IN os` THEN
  UNDISCH_TAC `FINITE(k:I->bool)` THEN SPEC_TAC(`k:I->bool`,`k:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:I->A) x IN ring_carrier r /\ (pl:A->K) (h x) IN ring_carrier r' /\
    ring_product r k h IN os`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

let RING_SUM_DELTA_FAMILY = prove
 (`!(r:A ring) (u:J->bool) c dl j0.
        FINITE u /\ j0 IN u /\ (!j. j IN u ==> c j IN ring_carrier r) /\
        (!j. j IN u ==> dl j = if j0 = j then ring_1 r else ring_0 r)
        ==> ring_sum r u (\j. ring_mul r (c j) (dl j)) = c j0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r u (\j:J. if j = j0 then (c:J->A) j0 else ring_0 r)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_CASES_TAC `j:J = j0` THENL
   [ASM_SIMP_TAC[RING_MUL_RID];
    SUBGOAL_THEN `~(j0:J = j)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]]]);;

let FUNCTION_TENSOR_REDUCTION_TENSOR = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr y z.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        (!i. i IN k
             ==> y i IN w i /\ z i IN sa i /\
                 !c. c IN b i
                     ==> function_pairing r (t i) (l i c) (y i) IN os /\
                         function_pairing kf (t' i) (l' i c) (z i) =
                         pl(function_pairing r (t i) (l i c) (y i)))
        ==> function_tensor r k t y IN function_box_lattice r os k t w b l /\
            group_div
              (FST(product_module (cartesian_product k t')
                     (\x:I->Y. ring_module kf)))
              (function_tensor kf k t' z)
              (function_tensor_reduction r kf pl k t t' b l zr
                 (function_tensor r k t y)) IN
            function_tensor_subspan kf k t' sa sb`,
  FTR_INIT_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_BOX_LATTICE_TENSOR THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `b:I->(X->A)->bool`; `l':I->(X->A)->Y->K`;
    `zr:I->(X->A)->Y->K`; `z:I->Y->K`] FUNCTION_TENSOR_SPAN_EXPANSION) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[function_tensor_reduction; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:I->Y` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y0:I->X->A` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN t i ==> (y:I->X->A) i x IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`;
    `\i:I. (l:I->(X->A)->X->A) i (y0 i)`; `y:I->X->A`]
   FUNCTION_TENSOR_PAIRING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `kf:K ring`; `os:A->bool`; `pl:A->K`; `k:I->bool`;
    `\i:I. function_pairing r (t i) ((l:I->(X->A)->X->A) i (y0 i))
                            ((y:I->X->A) i)`]
   RING_PRODUCT_SUBRING_MAP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let FUNCTION_TENSOR_REDUCTION_KERNEL = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr ph.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e) /\
        ph IN function_box_lattice r os k t w b l
        ==> (function_tensor_reduction r kf pl k t t' b l zr ph IN
             function_tensor_subspan kf k t' sa sb <=>
             ?d z. d IN os /\ pl d = ring_0 kf /\
                   z IN function_box_lattice r os k t w b l /\
                   ph = SND(product_module (cartesian_product k t)
                              (\x:I->X. ring_module r)) d z)`,
  FTR_INIT_TAC THEN
  ft_assum "function_box_lattice" (STRIP_ASSUME_TAC o REWRITE_RULE
   [function_box_lattice; IN_ELIM_THM]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `!y. y IN cartesian_product k b
          ==> (pl:A->K)
               (function_pairing r (cartesian_product k t)
                 (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))
                 (ph:(I->X)->A)) = ring_0 kf`
    ASSUME_TAC THENL
     [X_GEN_TAC `y0:I->X->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
        `sb:I->(Y->K)->bool`; `b:I->(X->A)->bool`; `l':I->(X->A)->Y->K`;
        `zr:I->(X->A)->Y->K`; `y0:I->X->A`;
        `function_tensor_reduction r kf (pl:A->K) k t (t':I->Y->bool) b l zr
           (ph:(I->X)->A)`] FUNCTION_TENSOR_SUBSPAN_PAIRING) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[function_tensor_reduction] THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `cartesian_product k (t':I->Y->bool)`;
        `cartesian_product k (b:I->(X->A)->bool)`;
        `function_tensor kf k t' (\i:I. (l':I->(X->A)->Y->K) i (y0 i))`;
        `\y:I->X->A. (pl:A->K)
           (function_pairing r (cartesian_product k t)
              (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))
              (ph:(I->X)->A))`;
        `\y:I->X->A. function_tensor kf k (t':I->Y->bool)
                      (\i. (zr:I->(X->A)->Y->K) i (y i))`]
       FUNCTION_PAIRING_SUM) THEN
      ASM_SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `cartesian_product k (b:I->(X->A)->bool)`;
        `\y:I->X->A. (pl:A->K)
           (function_pairing r (cartesian_product k t)
              (function_tensor r k t (\i. (l:I->(X->A)->X->A) i (y i)))
              (ph:(I->X)->A))`;
        `\y:I->X->A. function_pairing kf (cartesian_product k t')
           (function_tensor kf k t' (\i:I. (l':I->(X->A)->Y->K) i (y0 i)))
           (function_tensor kf k (t':I->Y->bool)
              (\i. (zr:I->(X->A)->Y->K) i (y i)))`;
        `y0:I->X->A`] RING_SUM_DELTA_FAMILY) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC FUNCTION_TENSOR_DUAL_QUOTIENT THEN
      MAP_EVERY EXISTS_TAC
       [`sa:I->(Y->K)->bool`; `sb:I->(Y->K)->bool`; `b:I->(X->A)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?e. !y. y IN cartesian_product k b
              ==> e y IN os /\
                  function_pairing r (cartesian_product k t)
                    (function_tensor r k t
                       (\i. (l:I->(X->A)->X->A) i (y i))) (ph:(I->X)->A) =
                  ring_mul r un (e y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`un:A`;
      `RESTRICTION (cartesian_product k t)
        (\x:I->X. ring_sum r (cartesian_product k b)
           (\y:I->X->A. ring_mul r (e y) (function_tensor r k t y x)))`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
      `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`;
      `e:(I->X->A)->A`] FUNCTION_BOX_LATTICE_COMBINATION) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `cartesian_product k (t:I->X->bool)`]
    THEN REWRITE_TAC[FUNCTION_MODULE_OPERATIONS] THEN REPEAT CONJ_TAC THENL
     [ft_assum "function_box" MP_TAC THEN
      SIMP_TAC[function_box; IN_ELIM_THM];
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      ASM_SIMP_TAC[RING_MUL; RESTRICTION; RING_SUM];
      X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
        `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `ph:(I->X)->A`; `x:I->X`]
       FUNCTION_BOX_EXPANSION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ASM_SIMP_TAC[RING_MUL; FUNCTION_TENSOR_AT; RING_PRODUCT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[FUNCTION_TENSOR_AT; RING_PRODUCT]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `z:(I->X)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
    `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
    `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`]
   FUNCTION_TENSOR_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`d:A`; `z:(I->X)->A`] o CONJUNCT2 o CONJUNCT2)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND(product_module (cartesian_product k t') (\x:I->Y. ring_module kf))
       (ring_0 kf)
       (function_tensor_reduction r kf (pl:A->K) k t t' b l zr
          (z:(I->X)->A)) =
    group_id(FST(product_module (cartesian_product k (t':I->Y->bool))
                   (\x:I->Y. ring_module (kf:K ring))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUNCTION_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `s:I->Y` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_REWRITE_TAC[function_tensor_reduction; RESTRICTION; RING_SUM];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
      `sb:I->(Y->K)->bool`] FUNCTION_TENSOR_SPAN_SUBMODULE) THEN
    SIMP_TAC[SUBMODULE_GEN]]);;

let FUNCTION_TENSOR_REDUCTION_ONTO = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr z.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        IMAGE pl os = ring_carrier kf /\
        (!i. i IN k ==> z i IN sa i)
        ==> ?ph. ph IN function_box_lattice r os k t w b l /\
                 group_div
                   (FST(product_module (cartesian_product k t')
                          (\x:I->Y. ring_module kf)))
                   (function_tensor kf k t' z)
                   (function_tensor_reduction r kf pl k t t' b l zr ph) IN
                 function_tensor_subspan kf k t' sa sb`,
  FTR_INIT_TAC THEN
  SUBGOAL_THEN
   `?d. !y. y IN cartesian_product k b
            ==> d y IN os /\
                (pl:A->K) (d y) =
                ring_product kf k
                  (\i. function_pairing kf (t' i)
                         ((l':I->(X->A)->Y->K) i (y i)) ((z:I->Y->K) i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
    ft_assum "ring_carrier" (MP_TAC o MATCH_MP (SET_RULE
     `IMAGE (f:A->K) s = u ==> !c. c IN u ==> ?d. d IN s /\ f d = c`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (cartesian_product k t)
     (\x:I->X. ring_sum r (cartesian_product k b)
        (\y:I->X->A. ring_mul r (d y) (function_tensor r k t y x)))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
    `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`;
    `d:(I->X->A)->A`] FUNCTION_BOX_LATTICE_COMBINATION) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `b:I->(X->A)->bool`; `l':I->(X->A)->Y->K`;
    `zr:I->(X->A)->Y->K`; `z:I->Y->K`] FUNCTION_TENSOR_SPAN_EXPANSION) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[function_tensor_reduction; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:I->Y` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:I->X->A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of the span by the smaller span, and the reduction as a map  *)
(* of the lattice onto it.                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_SUBQUOTIENT_CLAUSES = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) sa sb.
        module r (G,e) /\ submodule r (G,e) sa /\ submodule r (G,e) sb /\
        sb SUBSET sa
        ==> module r (quotient_module (subgroup_generated G sa,e) sb) /\
            group_carrier
             (FST(quotient_module (subgroup_generated G sa,e) sb)) =
            {right_coset (subgroup_generated G sa) sb x | x | x IN sa} /\
            group_id(FST(quotient_module (subgroup_generated G sa,e) sb)) =
            sb /\
            (!x y. x IN sa /\ y IN sa
                   ==> group_mul
                        (FST(quotient_module (subgroup_generated G sa,e) sb))
                        (right_coset (subgroup_generated G sa) sb x)
                        (right_coset (subgroup_generated G sa) sb y) =
                       right_coset (subgroup_generated G sa) sb
                        (group_mul G x y)) /\
            (!a x. a IN ring_carrier r /\ x IN sa
                   ==> SND(quotient_module (subgroup_generated G sa,e) sb) a
                        (right_coset (subgroup_generated G sa) sb x) =
                       right_coset (subgroup_generated G sa) sb (e a x)) /\
            (!x y. x IN sa /\ y IN sa
                   ==> (right_coset (subgroup_generated G sa) sb x =
                        right_coset (subgroup_generated G sa) sb y <=>
                        group_div G x y IN sb)) /\
            (!x. x IN sa
                 ==> group_inv
                      (FST(quotient_module (subgroup_generated G sa,e) sb))
                      (right_coset (subgroup_generated G sa) sb x) =
                     right_coset (subgroup_generated G sa) sb
                      (group_inv G x)) /\
            (!x. x IN sa
                 ==> (right_coset (subgroup_generated G sa) sb x = sb <=>
                      x IN sb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `sa subgroup_of (G:B group) /\ sb subgroup_of G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (subgroup_generated G sa) = group_mul (G:B group) /\
    group_inv (subgroup_generated G sa) = group_inv G /\
    group_carrier (subgroup_generated G sa) = sa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group (subgroup_generated (G:B group) sa) /\
    module r (subgroup_generated G sa,(e:A->B->B)) /\
    submodule r (subgroup_generated G sa,e) sb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; MODULE_SUBMODULE;
                 SUBMODULE_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `G' = subgroup_generated (G:B group) sa` THEN
  SUBGOAL_THEN `sb normal_subgroup_of (G':B group) /\ sb subgroup_of G'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; QUOTIENT_GROUP_ID;
               QUOTIENT_GROUP_MUL; QUOTIENT_GROUP_INV; QUOTIENT_MODULE_SMUL;
               RIGHT_COSET_EQ; RIGHT_COSET_EQ_SUBGROUP; group_div]);;

let FUNCTION_TENSOR_QUOTIENT = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v.
        module r (function_tensor_quotient r k t w v) /\
        group_carrier(FST(function_tensor_quotient r k t w v)) =
        {function_tensor_class r k t w v f | f |
         f IN function_tensor_span r k t w} /\
        group_id(FST(function_tensor_quotient r k t w v)) =
        function_tensor_subspan r k t w v /\
        (!f h. f IN function_tensor_span r k t w /\
               h IN function_tensor_span r k t w
               ==> group_mul (FST(function_tensor_quotient r k t w v))
                     (function_tensor_class r k t w v f)
                     (function_tensor_class r k t w v h) =
                   function_tensor_class r k t w v
                     (group_mul
                       (FST(product_module (cartesian_product k t)
                              (\x:I->X. ring_module r))) f h)) /\
        (!a f. a IN ring_carrier r /\ f IN function_tensor_span r k t w
               ==> SND(function_tensor_quotient r k t w v) a
                     (function_tensor_class r k t w v f) =
                   function_tensor_class r k t w v
                     (SND(product_module (cartesian_product k t)
                            (\x:I->X. ring_module r)) a f)) /\
        (!f h. f IN function_tensor_span r k t w /\
               h IN function_tensor_span r k t w
               ==> (function_tensor_class r k t w v f =
                    function_tensor_class r k t w v h <=>
                    group_div
                      (FST(product_module (cartesian_product k t)
                             (\x:I->X. ring_module r))) f h IN
                    function_tensor_subspan r k t w v)) /\
        (!f. f IN function_tensor_span r k t w
             ==> group_inv (FST(function_tensor_quotient r k t w v))
                   (function_tensor_class r k t w v f) =
                 function_tensor_class r k t w v
                   (group_inv
                     (FST(product_module (cartesian_product k t)
                            (\x:I->X. ring_module r))) f)) /\
        (!f. f IN function_tensor_span r k t w
             ==> (function_tensor_class r k t w v f =
                  function_tensor_subspan r k t w v <=>
                  f IN function_tensor_subspan r k t w v))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[function_tensor_quotient; function_tensor_class] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `function_tensor_span (r:A ring) k (t:I->X->bool) w`;
    `function_tensor_subspan (r:A ring) k (t:I->X->bool) w v`]
   MODULE_SUBQUOTIENT_CLAUSES) THEN
  REWRITE_TAC[PAIR; FUNCTION_MODULE; FUNCTION_TENSOR_SPAN_SUBMODULE]);;

let FUNCTION_TENSOR_REDUCTION_CLASS = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr y z.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        (!i. i IN k
             ==> y i IN w i /\ z i IN sa i /\
                 !c. c IN b i
                     ==> function_pairing r (t i) (l i c) (y i) IN os /\
                         function_pairing kf (t' i) (l' i c) (z i) =
                         pl(function_pairing r (t i) (l i c) (y i)))
        ==> function_tensor r k t y IN function_box_lattice r os k t w b l /\
            function_tensor_class kf k t' sa sb
              (function_tensor_reduction r kf pl k t t' b l zr
                 (function_tensor r k t y)) =
            function_tensor_class kf k t' sa sb (function_tensor kf k t' z)`,
  FTR_INIT_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
    `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
    `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`;
    `y:I->X->A`; `z:I->Y->K`] FUNCTION_TENSOR_REDUCTION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`] FUNCTION_TENSOR_QUOTIENT) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`function_tensor kf k t' (z:I->Y->K)`;
    `function_tensor_reduction r kf (pl:A->K) k t (t':I->Y->bool) b l zr
       (function_tensor r k t (y:I->X->A))`] o el 5 o CONJUNCTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FUNCTION_TENSOR_IN_SPAN THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
        `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
        `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
        `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`]
       FUNCTION_TENSOR_REDUCTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let FUNCTION_TENSOR_REDUCTION_QUOTIENT = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr.
        os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        IMAGE pl os = ring_carrier kf /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e)
        ==> group_homomorphism
              (subgroup_generated
                (FST(product_module (cartesian_product k t)
                       (\x:I->X. ring_module r)))
                (function_box_lattice r os k t w b l),
               FST(function_tensor_quotient kf k t' sa sb))
              (\ph. function_tensor_class kf k t' sa sb
                     (function_tensor_reduction r kf pl k t t' b l zr ph)) /\
            IMAGE (\ph. function_tensor_class kf k t' sa sb
                         (function_tensor_reduction r kf pl k t t' b l zr
                            ph))
                  (function_box_lattice r os k t w b l) =
            group_carrier(FST(function_tensor_quotient kf k t' sa sb)) /\
            (!d ph.
                d IN os /\ ph IN function_box_lattice r os k t w b l
                ==> function_tensor_class kf k t' sa sb
                      (function_tensor_reduction r kf pl k t t' b l zr
                        (SND(product_module (cartesian_product k t)
                               (\x:I->X. ring_module r)) d ph)) =
                    SND(function_tensor_quotient kf k t' sa sb) (pl d)
                      (function_tensor_class kf k t' sa sb
                        (function_tensor_reduction r kf pl k t t' b l zr
                           ph))) /\
            (!ph. ph IN function_box_lattice r os k t w b l
                  ==> (function_tensor_class kf k t' sa sb
                         (function_tensor_reduction r kf pl k t t' b l zr
                            ph) =
                       group_id(FST(function_tensor_quotient kf k t' sa sb))
                       <=>
                       ?d z. d IN os /\ pl d = ring_0 kf /\
                             z IN function_box_lattice r os k t w b l /\
                             ph = SND(product_module (cartesian_product k t)
                                        (\x:I->X. ring_module r)) d z))`,
  FTR_INIT_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
    `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`]
   FUNCTION_BOX_LATTICE_SUBMODULE) THEN
  ASM_REWRITE_TAC[SUBMODULE_GEN] THEN
  ft_assum "subring_of" (fun sth ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sth]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`] FUNCTION_TENSOR_SPAN_SUBMODULE) THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  MAP_EVERY (fun (th,f) ->
    MP_TAC(ISPECL
     [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
      `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
      `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
      `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`]
     th) THEN
    ASM_REWRITE_TAC[] THEN f)
   [FUNCTION_TENSOR_REDUCTION_KERNEL,
    (SUBGOAL_THEN
      `?un. un IN os /\ (pl:A->K) un = ring_0 kf /\
            !d. d IN os /\ pl d = ring_0 kf
                ==> ?e. e IN os /\ d = ring_mul r un e`
     (fun th -> REWRITE_TAC[th]) THENL
      [EXISTS_TAC `un:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(LABEL_TAC "rk"));
    FUNCTION_TENSOR_REDUCTION_ONTO,DISCH_THEN(LABEL_TAC "ro");
    FUNCTION_TENSOR_REDUCTION,
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
      LABEL_TAC s (el i (CONJUNCTS th))) ["rs",0; "ra",1; "rl",2])] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `k:I->bool`; `t':I->Y->bool`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`] FUNCTION_TENSOR_QUOTIENT) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["qc",1; "qi",2; "qm",3; "qs",4; "qe",5; "qv",6; "qz",7]) THEN
  ABBREV_TAC
   `lat = function_box_lattice (r:A ring) os k (t:I->X->bool) w b l` THEN
  ABBREV_TAC
   `vm = function_tensor_reduction r kf (pl:A->K) k (t:I->X->bool)
           (t':I->Y->bool) b l zr` THEN
  ABBREV_TAC
   `cl = function_tensor_class (kf:K ring) k (t':I->Y->bool) sa sb` THEN
  ABBREV_TAC
   `sat = function_tensor_span (kf:K ring) k (t':I->Y->bool) sa` THEN
  ABBREV_TAC
   `sbt = function_tensor_subspan (kf:K ring) k (t':I->Y->bool) sa sb` THEN
  SUBGOAL_THEN
   `!f:(I->Y)->K.
        f IN sat
        ==> f IN group_carrier(FST(product_module (cartesian_product k t')
                                     (\x:I->Y. ring_module (kf:K ring))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(c /\ a) /\ (c /\ a ==> b) /\ d ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:A`; `ph:(I->X)->A`] THEN STRIP_TAC THEN
    ft_use "rl" [`d:A`; `ph:(I->X)->A`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "qs" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `group_carrier
       (subgroup_generated
         (FST(product_module (cartesian_product k t)
                (\x:I->X. ring_module (r:A ring))))
         (lat:((I->X)->A)->bool)) = lat`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "qc" SUBST1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `ph:(I->X)->A` THEN
      DISCH_TAC THEN EXISTS_TAC `(vm:((I->X)->A)->(I->Y)->K) ph` THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`ph:(I->X)->A`; `ph':(I->X)->A`] THEN
      STRIP_TAC THEN
      ft_use "ra" [`ph:(I->X)->A`; `ph':(I->X)->A`] SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "qm" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC;
    X_GEN_TAC `ph:(I->X)->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "u1")) THEN
  USE_THEN "qc" SUBST1_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `ph:(I->X)->A` THEN DISCH_TAC THEN
    EXISTS_TAC `(vm:((I->X)->A)->(I->Y)->K) ph` THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `hh = IMAGE (\ph:(I->X)->A. (cl:((I->Y)->K)->((I->Y)->K)->bool)
                 ((vm:((I->X)->A)->(I->Y)->K) ph))
               (lat:((I->X)->A)->bool)` THEN
  SUBGOAL_THEN
   `(hh:(((I->Y)->K)->bool)->bool) subgroup_of
    FST(function_tensor_quotient (kf:K ring) k (t':I->Y->bool) sa sb)`
  MP_TAC THENL
   [EXPAND_TAC "hh" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module (r:A ring))))
       (lat:((I->X)->A)->bool)` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
    REWRITE_TAC[subgroup_of] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
      LABEL_TAC s (el i (CONJUNCTS th))) ["s1",1; "s2",2; "s3",3])] THEN
  SUBGOAL_THEN
   `!c a. c IN ring_carrier kf /\
          a IN (hh:(((I->Y)->K)->bool)->bool)
          ==> SND(function_tensor_quotient (kf:K ring) k (t':I->Y->bool)
                    sa sb) c a IN hh`
  (LABEL_TAC "s4") THENL
   [EXPAND_TAC "hh" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    X_GEN_TAC `ph:(I->X)->A` THEN DISCH_TAC THEN
    ft_assum "ring_carrier" (MP_TAC o MATCH_MP (SET_RULE
     `IMAGE (f:A->K) s = u ==> !c. c IN u ==> ?d. d IN s /\ f d = c`)) THEN
    DISCH_THEN(MP_TAC o SPEC `c:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `SND(product_module (cartesian_product k t)
            (\x:I->X. ring_module (r:A ring))) d (ph:(I->X)->A)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ft_use "rl" [`d:A`; `ph:(I->X)->A`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "qs" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!f. f IN function_tensor_span kf k (t':I->Y->bool) sa
        ==> f IN sat /\
            (cl:((I->Y)->K)->((I->Y)->K)->bool) f IN
            (hh:(((I->Y)->K)->bool)->bool)`
  (fun th -> ASM_SMT_TAC[th]) THEN
  REWRITE_TAC[function_tensor_span] THEN
  MP_TAC(ISPECL
   [`kf:K ring`;
    `FST(product_module (cartesian_product k t')
           (\x:I->Y. ring_module (kf:K ring)))`;
    `SND(product_module (cartesian_product k t')
           (\x:I->Y. ring_module (kf:K ring)))`;
    `{function_tensor kf k t' z | z |
      !i:I. i IN k ==> z i IN (sa:I->(Y->K)->bool) i}`;
    `\f. f IN (sat:((I->Y)->K)->bool) /\
         (cl:((I->Y)->K)->((I->Y)->K)->bool) f IN
         (hh:(((I->Y)->K)->bool)->bool)`] MODULE_SPAN_INDUCT) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:I->Y->K` THEN DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "sat" THEN MATCH_MP_TAC FUNCTION_TENSOR_IN_SPAN THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ft_use "ro" [`z:I->Y->K`]
     (X_CHOOSE_THEN `ph:(I->X)->A` STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ph:(I->X)->A` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ft_use "qz"
     [`group_id(FST(product_module (cartesian_product k t')
                      (\x:I->Y. ring_module (kf:K ring))))`]
     (fun th -> SUBGOAL_THEN (rand(concl th))
                 (fun th2 -> SUBST1_TAC(EQ_MP (SYM th) th2))) THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "qi" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`f:(I->Y)->K`; `h:(I->Y)->K`] THEN
    REPEAT DISCH_TAC THEN
    ft_use "s3"
     [`(cl:((I->Y)->K)->((I->Y)->K)->bool) f`;
      `(cl:((I->Y)->K)->((I->Y)->K)->bool) h`] MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "qm" [`f:(I->Y)->K`; `h:(I->Y)->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:(I->Y)->K` THEN REPEAT DISCH_TAC THEN
    ft_use "s2" [`(cl:((I->Y)->K)->((I->Y)->K)->bool) f`] MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "qv" [`f:(I->Y)->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:K`; `f:(I->Y)->K`] THEN REPEAT DISCH_TAC THEN
    ft_use "s4" [`c:K`; `(cl:((I->Y)->K)->((I->Y)->K)->bool) f`] MP_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "qs" [`c:K`; `f:(I->Y)->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One factor: a finite basis of a submodule of functions over a field has   *)
(* a dual system; a lattice with a basis has integral coordinates; and a     *)
(* semilinear map of the lattice onto a quotient of two submodules, whose    *)
(* kernel is the multiples by the kernel of the residue map, gives a dual    *)
(* quotient with the residues of the coordinates.                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_FUNCTIONAL_SUBRING = prove
 (`!(r:A ring) os (G:B group) (e:A->B->B) fn s.
        os subring_of r /\
        group_homomorphism (G,ring_additive_group r) fn /\
        (!a x. a IN os /\ x IN group_carrier G
               ==> e a x IN group_carrier G /\
                   fn (e a x) = ring_mul r a (fn x)) /\
        (!x. x IN s /\ x IN group_carrier G ==> fn x IN os)
        ==> !x. x IN module_span (subring_generated r os) (G,e) s
                ==> fn x IN os`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_INDUCT THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_SUBRING_0;
               IN_SUBRING_ADD; IN_SUBRING_NEG; IN_SUBRING_MUL]);;

let FUNCTION_BASIS_DUAL_SYSTEM = prove
 (`!(r:A ring) (s:X->bool) w b.
        field r /\ FINITE s /\ FINITE b /\
        submodule r (product_module s (\x:X. ring_module r)) w /\
        module_basis r
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) w,
           SND(product_module s (\x:X. ring_module r))) b
        ==> ?l. function_dual_system r s w b l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `w subgroup_of FST(product_module s (\x:X. ring_module (r:A ring))) /\
    group_carrier
     (subgroup_generated (FST(product_module s (\x:X. ring_module r))) w) =
    w /\
    module r
     (subgroup_generated (FST(product_module s (\x:X. ring_module r))) w,
      SND(product_module s (\x:X. ring_module r)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBMODULE_GEN]; DISCH_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(product_module s (\x:X. ring_module (r:A ring)))`;
      `SND(product_module s (\x:X. ring_module (r:A ring)))`;
      `w:(X->A)->bool`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; FUNCTION_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c:X->A. c IN b ==> c IN w) /\
    (!c:X->A. c IN w
              ==> c IN group_carrier
                        (FST(product_module s (\x:X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST(product_module s (\x:X. ring_module (r:A ring))))
                        w`;
    `SND(product_module s (\x:X. ring_module (r:A ring)))`;
    `\c:X->A. c`; `b:(X->A)->bool`] MODULE_DUAL_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[IMAGE_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `fd:(X->A)->(X->A)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fd0") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!c c'. c IN b /\ c' IN b
           ==> (fd:(X->A)->(X->A)->A) c c' =
               if c = c' then ring_1 r else ring_0 r`
  (LABEL_TAC "fdd") THENL
   [REPEAT STRIP_TAC THEN
    ft_use "fd0" [`c:X->A`; `c':X->A`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `c:X->A = c'` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(c':X->A = c)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fd0" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c. c IN b
        ==> ?l. l IN group_carrier
                      (FST(product_module s (\x:X. ring_module (r:A ring)))) /\
                !f. f IN w
                    ==> (fd:(X->A)->(X->A)->A) c f = function_pairing r s l f`
  MP_TAC THENL
   [X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC FUNCTION_FUNCTIONAL_EXTEND THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(X->A)->X->A` (LABEL_TAC "lr")) THEN
  EXISTS_TAC `l:(X->A)->X->A` THEN
  SUBGOAL_THEN `(b:(X->A)->bool) SUBSET w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[function_dual_system] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:X->A`; `x:X`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST(product_module s (\x:X. ring_module (r:A ring))))
                        w`;
    `SND(product_module s (\x:X. ring_module (r:A ring)))`;
    `\c:X->A. c`; `b:(X->A)->bool`; `f:X->A`]
   MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
  ASM_SIMP_TAC[IMAGE_ID] THEN ANTS_TAC THENL
   [ft_assum "module_basis"
     (MP_TAC o CONJUNCT2 o REWRITE_RULE[module_basis]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(X->A)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fe"))) THEN
  SUBGOAL_THEN
   `!c0. c0 IN b
         ==> function_pairing r s ((l:(X->A)->X->A) c0) f =
             (cc:(X->A)->A) c0`
  ASSUME_TAC THENL
   [X_GEN_TAC `c0:X->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `function_pairing r s ((l:(X->A)->X->A) c0) f =
      (fd:(X->A)->(X->A)->A) c0 f`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "fe" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `subgroup_generated
        (FST(product_module s (\x:X. ring_module (r:A ring)))) w`;
      `SND(product_module s (\x:X. ring_module (r:A ring)))`;
      `b:(X->A)->bool`; `\c:X->A. c`; `fd:(X->A)->(X->A)->A`;
      `b:(X->A)->bool`; `cc:(X->A)->A`; `c0:X->A`]
     MODULE_DUAL_FAMILY_COEFFICIENT) THEN
    ASM_SIMP_TAC[IMAGE_ID; SUBSET_REFL; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REMOVE_THEN "fe" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`FST(product_module s (\x:X. ring_module (r:A ring)))`;
    `w:(X->A)->bool`; `b:(X->A)->bool`;
    `\i:X->A. SND(product_module s (\x:X. ring_module (r:A ring)))
                 ((cc:(X->A)->A) i) i`] GROUP_SUM_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; FUNCTION_MODULE]; ALL_TAC] THEN
    X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
    ft_assum "submodule"
     (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[SUBMODULE_GEN]) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:X->bool`; `b:(X->A)->bool`; `cc:(X->A)->A`;
    `\c:X->A. c`] FUNCTION_MODULE_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let FUNCTION_PAIRING_LINEAR = prove
 (`!(r:A ring) (s:X->bool) l.
        FINITE s /\ (!x. x IN s ==> l x IN ring_carrier r)
        ==> group_homomorphism
              (FST(product_module s (\x:X. ring_module r)),
               ring_additive_group r) (function_pairing r s l) /\
            (!f h. f IN group_carrier
                         (FST(product_module s (\x:X. ring_module r))) /\
                   h IN group_carrier
                         (FST(product_module s (\x:X. ring_module r)))
                   ==> function_pairing r s l
                         (group_mul
                           (FST(product_module s (\x:X. ring_module r)))
                           f h) =
                       ring_add r (function_pairing r s l f)
                                  (function_pairing r s l h)) /\
            (!a f. a IN ring_carrier r /\
                   f IN group_carrier
                         (FST(product_module s (\x:X. ring_module r)))
                   ==> function_pairing r s l
                         (SND(product_module s (\x:X. ring_module r)) a f) =
                       ring_mul r a (function_pairing r s l f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FUNCTION_PAIRING_FUNCTIONAL) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  SIMP_TAC[RING_ADDITIVE_GROUP]);;

let FUNCTION_LATTICE_COORDINATES = prove
 (`!(r:A ring) os (s:X->bool) w la b l.
        os subring_of r /\ function_dual_system r s w b l /\
        la SUBSET w /\
        submodule (subring_generated r os)
          (product_module s (\x:X. ring_module r)) la /\
        module_basis (subring_generated r os)
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,
           SND(product_module s (\x:X. ring_module r))) b
        ==> b SUBSET la /\
            !f c. f IN la /\ c IN b
                  ==> function_pairing r s (l c) f IN os`,
  REWRITE_TAC[function_dual_system] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
        (concl th))) THEN
  SUBGOAL_THEN
   `la subgroup_of FST(product_module s (\x:X. ring_module (r:A ring))) /\
    (!a f. a IN os /\ f IN la
           ==> SND(product_module s (\x:X. ring_module r)) a f IN la)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated r os)
        (product_module s (\x:X. ring_module (r:A ring))) la` THEN
    ASM_SIMP_TAC[SUBMODULE_GEN; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (FST(product_module s (\x:X. ring_module (r:A ring))))
                         la) = la /\
    (!a:A. a IN os ==> a IN ring_carrier r) /\
    (!f:X->A. f IN la
              ==> f IN group_carrier
                        (FST(product_module s (\x:X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[subring_of; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:(X->A)->bool) SUBSET la` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  X_GEN_TAC `c:X->A` THEN ASM_CASES_TAC `(c:X->A) IN b` THEN
  ASM_REWRITE_TAC[] THEN
  ft_assum "module_basis"
   (MP_TAC o CONJUNCT2 o REWRITE_RULE[module_basis]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_FUNCTIONAL_SUBRING THEN REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:X->bool`; `(l:(X->A)->X->A) c`]
    FUNCTION_PAIRING_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FUNCTION_MODULE_CARRIER];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `c':X->A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]]);;


let FLR_INIT_TAC =
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    LABEL_TAC "usl" (el 16 (CONJUNCTS th)) THEN
    LABEL_TAC "uk" (el 17 (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  ft_assum "subring_of" (fun sth ->
    ft_assum "ring_homomorphism"
     (STRIP_ASSUME_TAC o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBRING_GENERATED;
                   MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sth] o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET]
     (MATCH_MP SUBRING_OF_IMP_SUBSET sth))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `s:X->bool`; `w:(X->A)->bool`;
    `la:(X->A)->bool`; `b:(X->A)->bool`; `l:(X->A)->X->A`]
   FUNCTION_LATTICE_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `la subgroup_of FST(product_module s (\x:X. ring_module (r:A ring))) /\
    (!a f. a IN os /\ f IN la
           ==> SND(product_module s (\x:X. ring_module r)) a f IN la)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated r os)
        (product_module s (\x:X. ring_module (r:A ring))) la` THEN
    ASM_SIMP_TAC[SUBMODULE_GEN; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (FST(product_module s (\x:X. ring_module (r:A ring))))
                         la) = la /\
    (!f:X->A. f IN la
              ==> f IN group_carrier
                        (FST(product_module s (\x:X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sa subgroup_of FST(product_module s' (\x:Y. ring_module (kf:K ring)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `FST(product_module s' (\x:Y. ring_module (kf:K ring)))`;
    `SND(product_module s' (\x:Y. ring_module (kf:K ring)))`;
    `sa:(Y->K)->bool`; `sb:(Y->K)->bool`] MODULE_SUBQUOTIENT_CLAUSES) THEN
  ASM_REWRITE_TAC[PAIR; FUNCTION_MODULE] THEN
  ABBREV_TAC
   `cs = right_coset
          (subgroup_generated
            (FST(product_module s' (\x:Y. ring_module (kf:K ring)))) sa)
          (sb:(Y->K)->bool)` THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["qc",1; "qi",2; "qm",3; "qs",4; "qe",5; "qv",6; "qz",7]);;

let FUNCTION_LATTICE_REDUCTION_WELLDEFINED = prove
 (`!(r:A ring) os (kf:K ring) pl (s:X->bool) (s':Y->bool) w la b l sa sb
    vm u.
        field kf /\ os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\
        IMAGE pl os = ring_carrier kf /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e) /\
        FINITE s' /\ function_dual_system r s w b l /\ la SUBSET w /\
        submodule (subring_generated r os)
          (product_module s (\x:X. ring_module r)) la /\
        module_basis (subring_generated r os)
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,
           SND(product_module s (\x:X. ring_module r))) b /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sa /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sb /\
        sb SUBSET sa /\
        vm = quotient_module
               (subgroup_generated
                 (FST(product_module s' (\x:Y. ring_module kf))) sa,
                SND(product_module s' (\x:Y. ring_module kf))) sb /\
        group_homomorphism
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,FST vm) u /\
        IMAGE u la = group_carrier(FST vm) /\
        (!d y. d IN os /\ y IN la
               ==> u(SND(product_module s (\x:X. ring_module r)) d y) =
                   SND vm (pl d) (u y)) /\
        (!y. y IN la
             ==> (u y = group_id(FST vm) <=>
                  ?d z. d IN os /\ pl d = ring_0 kf /\ z IN la /\
                        y = SND(product_module s (\x:X. ring_module r)) d z))
        ==> !ph ph' c.
                ph IN la /\ ph' IN la /\ u ph = u ph' /\ c IN b
                ==> pl(function_pairing r s (l c) ph) =
                    pl(function_pairing r s (l c) ph')`,
  REPEAT GEN_TAC THEN FLR_INIT_TAC THEN
  MAP_EVERY X_GEN_TAC [`ph:X->A`; `ph':X->A`; `c:X->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_div (FST(product_module s (\x:X. ring_module (r:A ring))))
              ph ph' IN la`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:(X->A)->(Y->K)->bool)
     (group_div (FST(product_module s (\x:X. ring_module (r:A ring))))
                ph ph') =
    group_id(FST(vm:((Y->K)->bool)group#(K->((Y->K)->bool)->(Y->K)->bool)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_div] THEN
    ft_assum "group_homomorphism"
     (ft_mp SUBST1_TAC o
      REWRITE_RULE[group_div; CONJUNCT2 SUBGROUP_GENERATED] o
      SPECL [`ph:X->A`; `ph':X->A`] o MATCH_MP GROUP_HOMOMORPHISM_DIV) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(u:(X->A)->(Y->K)->bool) ph = u ph'` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM group_div] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    ft_assum "IMAGE" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ft_use "uk"
   [`group_div (FST(product_module s (\x:X. ring_module (r:A ring))))
               (ph:X->A) ph'`]
   (fun th -> SUBGOAL_THEN (lhand(concl th)) (fun th2 ->
      X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `z:X->A` STRIP_ASSUME_TAC)
        (EQ_MP th th2))) THENL
   [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (function_pairing r s ((l:(X->A)->X->A) c) ph)
               (function_pairing r s (l c) ph') =
    ring_mul r d (function_pairing r s (l c) z)`
  (MP_TAC o AP_TERM `pl:A->K`) THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:X->bool`; `(l:(X->A)->X->A) c`]
      FUNCTION_PAIRING_LINEAR) THEN
    ANTS_TAC THENL
     [ft_assum "function_dual_system"
       (MP_TAC o REWRITE_RULE[function_dual_system]) THEN
      ASM_MESON_TAC[FUNCTION_MODULE_CARRIER];
      DISCH_THEN(CONJUNCTS_THEN2
       (MP_TAC o SPECL [`ph:X->A`; `ph':X->A`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV)
       (MP_TAC o SPECL [`d:A`; `z:X->A`] o CONJUNCT2))] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_sub] THEN
  ASM_SIMP_TAC[IN_SUBRING_NEG; RING_MUL_LZERO] THEN
  REWRITE_TAC[GSYM ring_sub] THEN ASM_SIMP_TAC[RING_SUB_EQ_0]);;

let FUNCTION_LATTICE_REDUCTION_FUNCTIONAL = prove
 (`!(r:A ring) os (kf:K ring) pl (s:X->bool) (s':Y->bool) w la b l sa sb
    vm u.
        field kf /\ os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\
        IMAGE pl os = ring_carrier kf /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e) /\
        FINITE s' /\ function_dual_system r s w b l /\ la SUBSET w /\
        submodule (subring_generated r os)
          (product_module s (\x:X. ring_module r)) la /\
        module_basis (subring_generated r os)
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,
           SND(product_module s (\x:X. ring_module r))) b /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sa /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sb /\
        sb SUBSET sa /\
        vm = quotient_module
               (subgroup_generated
                 (FST(product_module s' (\x:Y. ring_module kf))) sa,
                SND(product_module s' (\x:Y. ring_module kf))) sb /\
        group_homomorphism
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,FST vm) u /\
        IMAGE u la = group_carrier(FST vm) /\
        (!d y. d IN os /\ y IN la
               ==> u(SND(product_module s (\x:X. ring_module r)) d y) =
                   SND vm (pl d) (u y)) /\
        (!y. y IN la
             ==> (u y = group_id(FST vm) <=>
                  ?d z. d IN os /\ pl d = ring_0 kf /\ z IN la /\
                        y = SND(product_module s (\x:X. ring_module r)) d z))
        ==> !c. c IN b
                ==> ?l'. l' IN group_carrier
                                (FST(product_module s'
                                       (\x:Y. ring_module kf))) /\
                         !ph a. ph IN la /\ a IN sa /\
                                u ph =
                                right_coset
                                 (subgroup_generated
                                   (FST(product_module s'
                                          (\x:Y. ring_module kf))) sa)
                                 sb a
                                ==> function_pairing kf s' l' a =
                                    pl(function_pairing r s (l c) ph)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "wd" (MATCH_MP FUNCTION_LATTICE_REDUCTION_WELLDEFINED th) THEN
    MP_TAC th) THEN
  FLR_INIT_TAC THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!ph a. ph IN la /\ a IN sa /\
           (u:(X->A)->(Y->K)->bool) ph = (cs:(Y->K)->(Y->K)->bool) a
           ==> (pl:A->K)
                (function_pairing r s ((l:(X->A)->X->A) c)
                   (@ph. ph IN la /\ u ph = cs a)) =
               pl (function_pairing r s (l c) ph)`
  (LABEL_TAC "gw") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "wd" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `ph:X->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN sa
        ==> ?ph. ph IN la /\
                 (u:(X->A)->(Y->K)->bool) ph = (cs:(Y->K)->(Y->K)->bool) a`
  (LABEL_TAC "ex") THENL
   [X_GEN_TAC `a:Y->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(cs:(Y->K)->(Y->K)->bool) a IN IMAGE (u:(X->A)->(Y->K)->bool) la`
    MP_TAC THENL
     [ft_assum "IMAGE" SUBST1_TAC THEN USE_THEN "qc" SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:X->bool`; `(l:(X->A)->X->A) c`]
    FUNCTION_PAIRING_LINEAR) THEN
  ANTS_TAC THENL
   [ft_assum "function_dual_system"
     (MP_TAC o REWRITE_RULE[function_dual_system]) THEN
    ASM_SMT_TAC[FUNCTION_MODULE_CARRIER];
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
      LABEL_TAC s (el i (CONJUNCTS th))) ["pa",1; "ps",2])] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `s':Y->bool`; `sa:(Y->K)->bool`;
    `\a:Y->K. (pl:A->K)
        (function_pairing r s ((l:(X->A)->X->A) c)
           (@ph. ph IN la /\
                 (u:(X->A)->(Y->K)->bool) ph =
                 (cs:(Y->K)->(Y->K)->bool) a))`]
   FUNCTION_FUNCTIONAL_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l1:Y->K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`ph:X->A`; `a:Y->K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:Y->K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "gw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RING_MODULE_FST_SND;
              GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module s' (\x:Y. ring_module (kf:K ring)))) sa) = sa`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:Y->K` THEN DISCH_TAC THEN
    ft_use "ex" [`a:Y->K`] (X_CHOOSE_THEN `ph:X->A` STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "gw" [`ph:X->A`; `a:Y->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a1:Y->K`; `a2:Y->K`] THEN STRIP_TAC THEN
    ft_use "ex" [`a1:Y->K`] (X_CHOOSE_THEN `p1:X->A` STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "ex" [`a2:Y->K`] (X_CHOOSE_THEN `p2:X->A` STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "gw" [`p1:X->A`; `a1:Y->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "gw" [`p2:X->A`; `a2:Y->K`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ft_use "gw"
     [`group_mul (FST(product_module s (\x:X. ring_module (r:A ring))))
                 (p1:X->A) p2`;
      `group_mul (FST(product_module s' (\x:Y. ring_module (kf:K ring))))
                 (a1:Y->K) a2`] SUBST1_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        ft_assum "group_homomorphism"
         (MP_TAC o SPECL [`p1:X->A`; `p2:X->A`] o CONJUNCT2 o
          REWRITE_RULE[GROUP_HOMOMORPHISM]) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "qm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:K`; `a:Y->K`] THEN STRIP_TAC THEN
  ft_assum "ring_carrier" (MP_TAC o MATCH_MP (SET_RULE
   `IMAGE (f:A->K) s = u ==> !c. c IN u ==> ?d. d IN s /\ f d = c`)) THEN
  DISCH_THEN(MP_TAC o SPEC `c1:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  ft_use "ex" [`a:Y->K`] (X_CHOOSE_THEN `ph:X->A` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ft_use "gw" [`ph:X->A`; `a:Y->K`] SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ft_use "gw"
   [`SND(product_module s (\x:X. ring_module (r:A ring))) d (ph:X->A)`;
    `SND(product_module s' (\x:Y. ring_module (kf:K ring))) c1 (a:Y->K)`]
   SUBST1_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ft_assum "submodule"
       (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[SUBMODULE_GEN]) THEN
      ASM_REWRITE_TAC[];
      ft_use "usl" [`d:A`; `ph:X->A`] SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "qs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let FUNCTION_LATTICE_REDUCTION_DUAL = prove
 (`!(r:A ring) os (kf:K ring) pl (s:X->bool) (s':Y->bool) w la b l sa sb
    vm u.
        field kf /\ os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\
        IMAGE pl os = ring_carrier kf /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e) /\
        FINITE s' /\ function_dual_system r s w b l /\ la SUBSET w /\
        submodule (subring_generated r os)
          (product_module s (\x:X. ring_module r)) la /\
        module_basis (subring_generated r os)
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,
           SND(product_module s (\x:X. ring_module r))) b /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sa /\
        submodule kf (product_module s' (\x:Y. ring_module kf)) sb /\
        sb SUBSET sa /\
        vm = quotient_module
               (subgroup_generated
                 (FST(product_module s' (\x:Y. ring_module kf))) sa,
                SND(product_module s' (\x:Y. ring_module kf))) sb /\
        group_homomorphism
          (subgroup_generated
            (FST(product_module s (\x:X. ring_module r))) la,FST vm) u /\
        IMAGE u la = group_carrier(FST vm) /\
        (!d y. d IN os /\ y IN la
               ==> u(SND(product_module s (\x:X. ring_module r)) d y) =
                   SND vm (pl d) (u y)) /\
        (!y. y IN la
             ==> (u y = group_id(FST vm) <=>
                  ?d z. d IN os /\ pl d = ring_0 kf /\ z IN la /\
                        y = SND(product_module s (\x:X. ring_module r)) d z))
        ==> ?l' zr.
              function_dual_quotient kf s' sa sb b l' zr /\
              (!c. c IN b
                   ==> u c =
                       right_coset
                        (subgroup_generated
                          (FST(product_module s' (\x:Y. ring_module kf)))
                          sa) sb (zr c)) /\
              (!ph a c.
                   ph IN la /\ a IN sa /\ c IN b /\
                   u ph =
                   right_coset
                    (subgroup_generated
                      (FST(product_module s' (\x:Y. ring_module kf))) sa)
                    sb a
                   ==> function_pairing kf s' (l' c) a =
                       pl(function_pairing r s (l c) ph))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP FUNCTION_LATTICE_REDUCTION_FUNCTIONAL th) THEN
    MP_TAC th) THEN
  FLR_INIT_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':(X->A)->Y->K` (LABEL_TAC "lr")) THEN
  SUBGOAL_THEN
   `!a. a IN sa
        ==> ?ph. ph IN la /\
                 (u:(X->A)->(Y->K)->bool) ph = (cs:(Y->K)->(Y->K)->bool) a`
  (LABEL_TAC "ex") THENL
   [X_GEN_TAC `a:Y->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(cs:(Y->K)->(Y->K)->bool) a IN IMAGE (u:(X->A)->(Y->K)->bool) la`
    MP_TAC THENL
     [ft_assum "IMAGE" SUBST1_TAC THEN USE_THEN "qc" SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN b
        ==> ?z. z IN sa /\
                (u:(X->A)->(Y->K)->bool) c = (cs:(Y->K)->(Y->K)->bool) z`
  MP_TAC THENL
   [X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:(X->A)->(Y->K)->bool) c IN
      group_carrier
       (FST(vm:((Y->K)->bool)group#(K->((Y->K)->bool)->(Y->K)->bool)))`
    MP_TAC THENL
     [ft_assum "IMAGE" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[];
      USE_THEN "qc" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:(X->A)->Y->K` (LABEL_TAC "zr")) THEN
  MAP_EVERY EXISTS_TAC [`l':(X->A)->Y->K`; `zr:(X->A)->Y->K`] THEN
  ft_assum "function_dual_system" (fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s
      (el i (CONJUNCTS(REWRITE_RULE[function_dual_system] th))))
     ["d0",0; "d1",1; "d5",5]) THEN
  MP_TAC(GEN `c:X->A` (ISPECL
   [`r:A ring`; `s:X->bool`; `(l:(X->A)->X->A) c`]
   FUNCTION_PAIRING_LINEAR)) THEN
  DISCH_THEN(LABEL_TAC "pl") THEN
  SUBGOAL_THEN
   `!c x. c IN b /\ x IN s ==> (l:(X->A)->X->A) c x IN ring_carrier r`
  ASSUME_TAC THENL
   [ft_assum "function_dual_system"
     (MP_TAC o REWRITE_RULE[function_dual_system]) THEN
    ASM_MESON_TAC[FUNCTION_MODULE_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "zr" (fun th -> MESON_TAC[th]);
    USE_THEN "lr" (fun th -> MESON_TAC[th])] THEN
  REWRITE_TAC[function_dual_quotient] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`c:X->A`; `c':X->A`] THEN STRIP_TAC THEN
    ft_use "lr" [`c:X->A`]
     (MP_TAC o SPECL [`c':X->A`; `(zr:(X->A)->Y->K) c'`] o CONJUNCT2) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        ft_use "zr" [`c':X->A`] (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ft_use "d5" [`c:X->A`; `c':X->A`] SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:Y->K`; `c:X->A`] THEN STRIP_TAC THEN
    ft_use "lr" [`c:X->A`]
     (MP_TAC o SPECL
       [`group_id(FST(product_module s (\x:X. ring_module (r:A ring))))`;
        `a:Y->K`] o CONJUNCT2) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[];
        ft_assum "group_homomorphism"
         (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
        REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
        DISCH_THEN SUBST1_TAC THEN USE_THEN "qi" SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN
        USE_THEN "qz" (MP_TAC o SPEC `a:Y->K`) THEN
        SUBGOAL_THEN `(a:Y->K) IN sa` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pl" (MP_TAC o SPEC `c:X->A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:Y->K` THEN STRIP_TAC THEN
  ft_use "ex" [`a:Y->K`] (X_CHOOSE_THEN `ph:X->A` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c:X->A. c IN b ==> c IN la) /\
    (!c x. c IN b /\ x IN s ==> (c:X->A) x IN ring_carrier r) /\
    (ph:X->A) IN w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_MESON_TAC[SUBSET; FUNCTION_MODULE_CARRIER];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. !c. c IN b
            ==> e c IN os /\
                function_pairing r s ((l:(X->A)->X->A) c) ph =
                ring_mul r un (e c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ft_use "lr" [`c:X->A`]
     (MP_TAC o SPECL [`ph:X->A`; `a:Y->K`] o CONJUNCT2) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = RESTRICTION s
         (\x:X. ring_sum r b
           (\c:X->A. ring_mul r ((e:(X->A)->A) c) (c x)))` THEN
  SUBGOAL_THEN `(z:X->A) IN la` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:X->bool`; `b:(X->A)->bool`; `e:(X->A)->A`;
      `\c:X->A. c`] FUNCTION_MODULE_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:X->A` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ft_use "uk" [`ph:X->A`] (MP_TAC o snd o EQ_IMP_RULE) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`un:A`; `z:X->A`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUNCTION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:X->bool`] THEN
    REWRITE_TAC[FUNCTION_MODULE_OPERATIONS] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC FUNCTION_MODULE_RESTRICTION THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "z" THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[RING_SUM];
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN
      ft_assum "function_dual_system" (fun th ->
        ft_mp SUBST1_TAC (SPECL [`ph:X->A`; `x:X`]
          (el 6 (CONJUNCTS(REWRITE_RULE[function_dual_system] th))))) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    ft_use "qz" [`a:Y->K`]
     (fun th -> MATCH_MP_TAC(fst(EQ_IMP_RULE th))) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "qi" (SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `(u:(X->A)->(Y->K)->bool) ph` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Maps on spans (images inside a submodule, two semilinear maps that agree  *)
(* on generators) and the pure tensors under a permutation of every          *)
(* coordinate.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_IMAGE_IN = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (e':A->C->C) f s t.
        group_homomorphism (G,H) f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e a x IN group_carrier G /\ f (e a x) = e' a (f x)) /\
        submodule r (H,e') t /\
        (!x. x IN s /\ x IN group_carrier G ==> f x IN t)
        ==> !x. x IN module_span r (G,e) s ==> f x IN t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; submodule; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_INDUCT THEN ASM_SIMP_TAC[]);;

let MODULE_SPAN_SEMILINEAR_EQ = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (e':D->C->C) (h:A->D)
    f f' s.
        group_homomorphism (G,H) f /\ group_homomorphism (G,H) f' /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e a x IN group_carrier G /\
                   f (e a x) = e' (h a) (f x) /\
                   f' (e a x) = e' (h a) (f' x)) /\
        (!x. x IN s /\ x IN group_carrier G ==> f x = f' x)
        ==> !x. x IN module_span r (G,e) s ==> f x = f' x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_INDUCT THEN ASM_SIMP_TAC[]);;

let FUNCTION_TENSOR_PERMUTE = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) (pm:I->X->X) y.
        (!i x. i IN k /\ x IN t i ==> pm i x IN t i)
        ==> RESTRICTION (cartesian_product k t)
              (\x. function_tensor r k t y (RESTRICTION k (\i. pm i (x i)))) =
            function_tensor r k t (\i. RESTRICTION (t i) (\p. y i (pm i p)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[function_tensor; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:I->X` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_CARTESIAN_PRODUCT]) THEN
  SUBGOAL_THEN
   `RESTRICTION k (\i:I. (pm:I->X->X) i ((x:I->X) i)) IN
    cartesian_product k t`
  ASSUME_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]);;


the_interface := mg_s_tensor_saved_interface;;
type_invention_error := mg_s_tensor_saved_tie;;
