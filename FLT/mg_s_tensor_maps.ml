(* ========================================================================= *)
(* Maps of the functions on a finite product that send pure tensors to pure  *)
(* tensors: the box, its lattice and the spans are stable, and the           *)
(* reduction of the lattice commutes with them.                              *)
(* General algebra over any ring or field.                                   *)
(*                                                                           *)
(* Let fm be a module endomorphism of the functions on the product with      *)
(* fm (tensor of the y i) = tensor of the fx i (y i) for maps fx i of the    *)
(* functions on the factors. If every fx i maps w i (and v i) to itself,     *)
(* then fm maps the span of the pure tensors with factors in the w i (and    *)
(* the span of those with one factor in v i) to itself                       *)
(* (FUNCTION_TENSOR_SPAN_IMAGE). If the w i have dual systems with bases     *)
(* b i and every fx i maps b i into w i, then fm maps the box to itself,     *)
(* and its lattice over a subring os to itself when the coordinates of the   *)
(* fx i c, c in b i, lie in os (FUNCTION_BOX_IMAGE). If moreover the         *)
(* reductions of the factors intertwine fx i with maps fy i, and fq is the   *)
(* module endomorphism of the quotient of the spans induced by a map fm'     *)
(* that sends the tensor of the z i to the tensor of the fy i (z i), then    *)
(* the reduction of the lattice of the box intertwines fm with fq            *)
(* (FUNCTION_TENSOR_REDUCTION_EQUIVARIANT).                                  *)
(* ========================================================================= *)

let mg_s_tensor_maps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_tensor.ml";;
type_invention_error := mg_s_tensor_maps_saved_tie;;

let mg_s_tensor_maps_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The image of a span under a linear map, for a module that is not written  *)
(* as a pair, and the spans of pure tensors.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_IMAGE_IN_GEN = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (M':C group#(A->C->C)) f s t.
        group_homomorphism (FST M,FST M') f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M a x IN group_carrier(FST M) /\
                   f (SND M a x) = SND M' a (f x)) /\
        submodule r M' t /\
        (!x. x IN s /\ x IN group_carrier(FST M) ==> f x IN t)
        ==> !x. x IN module_span r M s ==> f x IN t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MATCH_ACCEPT_TAC MODULE_SPAN_IMAGE_IN);;

let FUNCTION_TENSOR_SPAN_IMAGE = prove
 (`!(r:A ring) (k:I->bool) (t:I->X->bool) w v fm fx.
        module_homomorphism r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r),
           product_module (cartesian_product k t) (\x:I->X. ring_module r))
          fm /\
        (!z. fm (function_tensor r k t z) =
             function_tensor r k t (\i. fx i (z i))) /\
        (!i z. i IN k /\ z IN w i ==> fx i z IN w i) /\
        (!i z. i IN k /\ z IN v i ==> fx i z IN v i)
        ==> (!z. z IN function_tensor_span r k t w
                 ==> fm z IN function_tensor_span r k t w) /\
            (!z. z IN function_tensor_subspan r k t w v
                 ==> fm z IN function_tensor_subspan r k t w v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL_GEN (ISPECL
   [`r:A ring`; `cartesian_product k (t:I->X->bool)`] FUNCTION_MODULE)) THEN
  STRIP_ASSUME_TAC(ISPECL
   [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
    `v:I->(X->A)->bool`] FUNCTION_TENSOR_SPAN_SUBMODULE) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
     [function_tensor_span];
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
     [function_tensor_subspan]] THEN
  MATCH_MP_TAC MODULE_SPAN_IMAGE_IN_GEN THEN
  EXISTS_TAC
   `product_module (cartesian_product k t)
                   (\x:I->X. ring_module (r:A ring))` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:I->X->A` THENL
   [DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUNCTION_TENSOR_IN_SPAN THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `j:I` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUNCTION_TENSOR_IN_SUBSPAN THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[]; EXISTS_TAC `j:I` THEN ASM_SIMP_TAC[]]]);;



(* ------------------------------------------------------------------------- *)
(* The box and its lattice: both are spanned by the pure tensors of the      *)
(* basis elements, over the ring and over the subring.                       *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_BOX_IMAGE = prove
 (`!(r:A ring) os (k:I->bool) (t:I->X->bool) w b l fm fx.
        field r /\ os subring_of r /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        module_homomorphism r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r),
           product_module (cartesian_product k t) (\x:I->X. ring_module r))
          fm /\
        (!y. fm (function_tensor r k t y) =
             function_tensor r k t (\i. fx i (y i))) /\
        (!i c. i IN k /\ c IN b i
               ==> fx i c IN w i /\
                   !c'. c' IN b i
                        ==> function_pairing r (t i) (l i c') (fx i c) IN os)
        ==> (!ph. ph IN function_box r k t w
                  ==> fm ph IN function_box r k t w) /\
            (!ph. ph IN function_box_lattice r os k t w b l
                  ==> fm ph IN function_box_lattice r os k t w b l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "fc" (el 6 (CONJUNCTS th))) THEN
  ft_assum "function_dual_system"
   (STRIP_ASSUME_TAC o MATCH_MP FUNCTION_DUAL_SYSTEM_FAMILY) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  ft_assum "subring_of" (fun sth ->
    ASSUME_TAC(MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sth) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET]
     (MATCH_MP SUBRING_OF_IMP_SUBSET sth))) THEN
  SUBGOAL_THEN
   `submodule r
      (product_module (cartesian_product k t) (\x:I->X. ring_module r))
      (function_box (r:A ring) k (t:I->X->bool) w) /\
    submodule (subring_generated r os)
      (product_module (cartesian_product k t) (\x:I->X. ring_module r))
      (function_box_lattice r os k t w b (l:I->(X->A)->X->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FUNCTION_BOX_SUBMODULE;
      MATCH_MP_TAC FUNCTION_BOX_LATTICE_SUBMODULE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `function_box (r:A ring) k (t:I->X->bool) w subgroup_of
    FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)) /\
    (!a f. a IN ring_carrier r /\ f IN function_box r k t w
           ==> SND(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)) a f IN
               function_box r k t w) /\
    function_box_lattice r os k t w b (l:I->(X->A)->X->A) subgroup_of
    FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)) /\
    (!a f. a IN os /\ f IN function_box_lattice r os k t w b l
           ==> SND(product_module (cartesian_product k t)
                     (\x:I->X. ring_module r)) a f IN
               function_box_lattice r os k t w b l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated r os)
        (product_module (cartesian_product k t) (\x:I->X. ring_module r))
        (function_box_lattice (r:A ring) os k (t:I->X->bool) w b
           (l:I->(X->A)->X->A))` THEN
    UNDISCH_TAC
     `submodule r
        (product_module (cartesian_product k t) (\x:I->X. ring_module r))
        (function_box (r:A ring) k (t:I->X->bool) w)` THEN
    ASM_REWRITE_TAC[SUBMODULE_GEN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module r)))
       (function_box (r:A ring) k (t:I->X->bool) w)) =
    function_box r k t w /\
    group_carrier
     (subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module r)))
       (function_box_lattice r os k t w b (l:I->(X->A)->X->A))) =
    function_box_lattice r os k t w b l /\
    (!f. f IN function_box r k t w
         ==> f IN group_carrier
                   (FST(product_module (cartesian_product k t)
                          (\x:I->X. ring_module r)))) /\
    (!f. f IN function_box_lattice r os k t w b l
         ==> f IN group_carrier
                   (FST(product_module (cartesian_product k t)
                          (\x:I->X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GSYM SUBSET] THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:I->bool`; `t:I->X->bool`; `w:I->(X->A)->bool`;
      `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`] FUNCTION_BOX_BASIS);
    MP_TAC(ISPECL
     [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
      `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`]
     FUNCTION_BOX_LATTICE_BASIS)] THEN
  ASM_REWRITE_TAC[module_basis] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
     [SYM(CONJUNCT2 th)]) THEN
  MATCH_MP_TAC MODULE_SPAN_IMAGE_IN THEN
  MAP_EVERY EXISTS_TAC
   [`FST(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`] THEN
  REWRITE_TAC[PAIR] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
     FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC]) THEN
  (CONJ_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
     ALL_TAC]) THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:I->X->A` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC FUNCTION_TENSOR_IN_BOX;
    MATCH_MP_TAC FUNCTION_BOX_LATTICE_TENSOR] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ft_use "fc" [`i:I`; `(y:I->X->A) i`] (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[]);;



(* ------------------------------------------------------------------------- *)
(* The reduction of the lattice of the box intertwines such maps: both       *)
(* sides are additive and semilinear over the reduction of the scalars, and  *)
(* they agree on the pure tensors of the basis elements.                     *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_TENSOR_REDUCTION_EQUIVARIANT = prove
 (`!(r:A ring) os (kf:K ring) pl (k:I->bool) (t:I->X->bool) (t':I->Y->bool)
    w b l sa sb l' zr fm fm' fq fx fy.
        field r /\ os subring_of r /\
        ring_homomorphism (subring_generated r os,kf) pl /\ FINITE k /\
        (!i. i IN k ==> function_dual_system r (t i) (w i) (b i) (l i)) /\
        (!i. i IN k
             ==> function_dual_quotient kf (t' i) (sa i) (sb i) (b i)
                                        (l' i) (zr i)) /\
        IMAGE pl os = ring_carrier kf /\
        (?un. un IN os /\ pl un = ring_0 kf /\
              !d. d IN os /\ pl d = ring_0 kf
                  ==> ?e. e IN os /\ d = ring_mul r un e) /\
        module_homomorphism r
          (product_module (cartesian_product k t) (\x:I->X. ring_module r),
           product_module (cartesian_product k t) (\x:I->X. ring_module r))
          fm /\
        module_homomorphism kf
          (function_tensor_quotient kf k t' sa sb,
           function_tensor_quotient kf k t' sa sb) fq /\
        (!y. fm (function_tensor r k t y) =
             function_tensor r k t (\i. fx i (y i))) /\
        (!z. z IN function_tensor_span kf k t' sa
             ==> fq (function_tensor_class kf k t' sa sb z) =
                 function_tensor_class kf k t' sa sb (fm' z)) /\
        (!z. fm' (function_tensor kf k t' z) =
             function_tensor kf k t' (\i. fy i (z i))) /\
        (!i c. i IN k /\ c IN b i
               ==> fx i c IN w i /\ fy i (zr i c) IN sa i /\
                   !c'. c' IN b i
                        ==> function_pairing r (t i) (l i c') (fx i c) IN os /\
                            function_pairing kf (t' i) (l' i c')
                              (fy i (zr i c)) =
                            pl(function_pairing r (t i) (l i c') (fx i c)))
        ==> !ph. ph IN function_box_lattice r os k t w b l
                 ==> function_tensor_class kf k t' sa sb
                       (function_tensor_reduction r kf pl k t t' b l zr
                          (fm ph)) =
                     fq (function_tensor_class kf k t' sa sb
                          (function_tensor_reduction r kf pl k t t' b l zr
                             ph))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["hm",8; "hq",9; "h3",10; "h8",11; "h4",12; "fc",13] THEN
    MP_TAC(MATCH_MP FUNCTION_TENSOR_REDUCTION_QUOTIENT
      (end_itlist CONJ (map (fun i -> el i cs) [1;2;3;4;5;6;7]))) THEN
    MP_TAC(end_itlist CONJ (map (fun i -> el i cs) [0;1;2;3;4;5;6]))) THEN
  FTR_INIT_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th))) ["hu",0; "im",1; "sl",2]) THEN
  ft_assum "subring_of" (fun sth ->
    ASSUME_TAC(MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sth)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
    `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`;
    `fm:((I->X)->A)->(I->X)->A`; `fx:I->(X->A)->X->A`]
   FUNCTION_BOX_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "hm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "h3" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fc" (fun th -> SIMP_TAC[th]);
    DISCH_THEN(LABEL_TAC "st" o CONJUNCT2)] THEN
  USE_THEN "hm" (fun th ->
    let th' = GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th in
    LABEL_TAC "gm" (CONJUNCT1 th') THEN LABEL_TAC "lm" (CONJUNCT2 th')) THEN
  USE_THEN "hq" (fun th ->
    let th' = GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th in
    LABEL_TAC "gq" (CONJUNCT1 th') THEN LABEL_TAC "lq" (CONJUNCT2 th')) THEN
  SUBGOAL_THEN
   `function_box_lattice r os k t w b (l:I->(X->A)->X->A) subgroup_of
    FST(product_module (cartesian_product k t) (\x:I->X. ring_module r)) /\
    (!a f. a IN os /\ f IN function_box_lattice r os k t w b l
           ==> SND(product_module (cartesian_product k t)
                     (\x:I->X. ring_module (r:A ring))) a f IN
               function_box_lattice r os k t w b l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
      `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`]
     FUNCTION_BOX_LATTICE_SUBMODULE) THEN
    ASM_SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module (r:A ring))))
       (function_box_lattice r os k t w b (l:I->(X->A)->X->A))) =
    function_box_lattice r os k t w b l /\
    (!f. f IN function_box_lattice r os k t w b l
         ==> f IN group_carrier
                   (FST(product_module (cartesian_product k t)
                          (\x:I->X. ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN function_box_lattice r os k t w b l
         ==> function_tensor_class kf k t' sa sb
               (function_tensor_reduction (r:A ring) (kf:K ring) pl k
                  (t:I->X->bool) (t':I->Y->bool) b
                  (l:I->(X->A)->X->A) zr ph) IN
             group_carrier(FST(function_tensor_quotient kf k t' sa sb))`
  (LABEL_TAC "uc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "im" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ph:(I->X)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module (r:A ring))))
       (function_box_lattice r os k t w b (l:I->(X->A)->X->A)),
      subgroup_generated
       (FST(product_module (cartesian_product k t)
              (\x:I->X. ring_module r)))
       (function_box_lattice r os k t w b l))
     (fm:((I->X)->A)->(I->X)->A)`
  (LABEL_TAC "hf") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  USE_THEN "hf" (fun th1 -> USE_THEN "hu" (fun th2 ->
    LABEL_TAC "h1" (REWRITE_RULE[o_DEF]
     (MATCH_MP GROUP_HOMOMORPHISM_COMPOSE (CONJ th1 th2))))) THEN
  USE_THEN "hu" (fun th1 -> USE_THEN "gq" (fun th2 ->
    LABEL_TAC "h2" (REWRITE_RULE[o_DEF]
     (MATCH_MP GROUP_HOMOMORPHISM_COMPOSE (CONJ th1 th2))))) THEN
  MP_TAC(ISPECL
   [`subring_generated (r:A ring) os`;
    `subgroup_generated
      (FST(product_module (cartesian_product k t)
             (\x:I->X. ring_module (r:A ring))))
      (function_box_lattice r os k t w b (l:I->(X->A)->X->A))`;
    `SND(product_module (cartesian_product k t)
           (\x:I->X. ring_module (r:A ring)))`;
    `FST(function_tensor_quotient (kf:K ring) k (t':I->Y->bool) sa sb)`;
    `SND(function_tensor_quotient (kf:K ring) k (t':I->Y->bool) sa sb)`;
    `pl:A->K`;
    `\ph. function_tensor_class kf k t' sa sb
           (function_tensor_reduction (r:A ring) (kf:K ring) pl k
              (t:I->X->bool) (t':I->Y->bool) b (l:I->(X->A)->X->A) zr
              ((fm:((I->X)->A)->(I->X)->A) ph))`;
    `\ph. (fq:(((I->Y)->K)->bool)->((I->Y)->K)->bool)
           (function_tensor_class kf k t' sa sb
             (function_tensor_reduction (r:A ring) (kf:K ring) pl k
                (t:I->X->bool) (t':I->Y->bool) b (l:I->(X->A)->X->A) zr
                ph))`;
    `IMAGE (function_tensor (r:A ring) k (t:I->X->bool))
           (cartesian_product k b)`]
   MODULE_SPAN_SEMILINEAR_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "h1" ACCEPT_TAC;
      USE_THEN "h2" ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`d:A`; `ph:(I->X)->A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(fm:((I->X)->A)->(I->X)->A) ph IN
        function_box_lattice r os k t w b (l:I->(X->A)->X->A) /\
        d IN ring_carrier r /\
        ph IN group_carrier
               (FST(product_module (cartesian_product k t)
                      (\x:I->X. ring_module (r:A ring)))) /\
        (pl:A->K) d IN ring_carrier kf`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ft_use "lm" [`d:A`; `ph:(I->X)->A`] SUBST1_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ft_use "sl" [`d:A`; `ph:(I->X)->A`] SUBST1_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "lq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "uc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    MP_TAC(ISPECL
     [`r:A ring`; `os:A->bool`; `k:I->bool`; `t:I->X->bool`;
      `w:I->(X->A)->bool`; `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`]
     FUNCTION_BOX_LATTICE_BASIS) THEN
    ASM_REWRITE_TAC[module_basis] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN ACCEPT_TAC] THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:I->X->A` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  USE_THEN "h3" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
    `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
    `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`;
    `\i:I. (fx:I->(X->A)->X->A) i ((y:I->X->A) i)`;
    `\i:I. (fy:I->(Y->K)->Y->K) i
            ((zr:I->(X->A)->Y->K) i ((y:I->X->A) i))`]
   FUNCTION_TENSOR_REDUCTION_CLASS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ft_use "fc" [`i:I`; `(y:I->X->A) i`] (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `os:A->bool`; `kf:K ring`; `pl:A->K`; `k:I->bool`;
    `t:I->X->bool`; `t':I->Y->bool`; `w:I->(X->A)->bool`;
    `b:I->(X->A)->bool`; `l:I->(X->A)->X->A`; `sa:I->(Y->K)->bool`;
    `sb:I->(Y->K)->bool`; `l':I->(X->A)->Y->K`; `zr:I->(X->A)->Y->K`;
    `y:I->X->A`;
    `\i:I. (zr:I->(X->A)->Y->K) i ((y:I->X->A) i)`]
   FUNCTION_TENSOR_REDUCTION_CLASS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `c:X->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ft_use "h8"
   [`function_tensor (kf:K ring) k (t':I->Y->bool)
       (\i. (zr:I->(X->A)->Y->K) i ((y:I->X->A) i))`]
   SUBST1_TAC THENL
   [MATCH_MP_TAC FUNCTION_TENSOR_IN_SPAN THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "h4" (fun th -> REWRITE_TAC[th]));;


the_interface := mg_s_tensor_maps_saved_interface;;
type_invention_error := mg_s_tensor_maps_saved_tie;;
