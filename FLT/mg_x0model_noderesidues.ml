(* ========================================================================= *)
(* The two residues of a node integer of X_0(N q) at a place fixed by the    *)
(* square of Frobenius: both are regular, and the values of the node integer *)
(* at the places over w are integral and reduce to one of their two values.  *)
(*                                                                           *)
(* Let (redbar,iota,(w1,r1),(w2,r2)) be a prolongation tuple of the field of *)
(* level N q over a place specialization sp with the order law at fixed      *)
(* places, and w an affine place of x0_function_field k N with               *)
(* Frobenius(Frobenius w) = w. A node integer at w is a function f in w1 and *)
(* in w2 that is regular at every place whose first reduction is w.          *)
(*                                                                           *)
(* X0NQ_NODE_INTEGER_ORDER_BOUNDS: for a node integer g with both residues   *)
(* not 0, ord_w iota(r1 g) + ord_(Frobenius w) iota(r2 g) is not negative    *)
(* and is at least the order of g at each place over w (the order law, the   *)
(* divisor of g, and CURVE_DIVISOR_IMAGE_COEFF_BOUNDS).                      *)
(* X0NQ_NODE_INTEGER_SHIFT_REGULAR: if neither residue of f has the value    *)
(* red c (c in v), both residues are regular and f has not the value c over  *)
(* w. X0NQ_NODE_INTEGER_VALUE_INTEGRAL: the values of f at the places over w *)
(* lie in v. X0NQ_NODE_RESIDUES_REGULAR_FIXED: the theorem; it does not say  *)
(* that the two values of the residues are equal.                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_noderesidues_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/powsubst.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/nodecrossing.ml";;
type_invention_error := true;;

let mg_x0model_noderesidues_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two general facts on curves.                                              *)
(* ------------------------------------------------------------------------- *)

(* The coefficient at y of the image of the divisor of x under a map pm of  *)
(* places, when x is regular at every place over y: it is not negative, and  *)
(* it is at least the order of x at each place over y.                       *)
let CURVE_DIVISOR_IMAGE_COEFF_BOUNDS = prove
 (`!k l (h:A->B) (pm:(B->bool)->C) D x y.
        D IN group_carrier(free_abelian_group {W | curve_place (k,l) h W}) /\
        (!W. curve_place (k,l) h W ==> dest_frag D W = curve_ord l W x) /\
        (!W. curve_place (k,l) h W /\ pm W = y ==> x IN W)
        ==> &0 <= dest_frag (frag_extend (frag_of o pm) D) y /\
            (!W. curve_place (k,l) h W /\ pm W = y
                 ==> curve_ord l W x <=
                     dest_frag (frag_extend (frag_of o pm) D) y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  INTRO_TAC "sup dd reg" THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  SUBGOAL_THEN
   `!W. W IN {W | W IN frag_support D /\ (pm:(B->bool)->C) W = y}
        ==> &0 <= dest_frag D (W:B->bool)`
  (LABEL_TAC "pos") THENL
   [X_GEN_TAC `W:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nn") THEN
  X_GEN_TAC `W0:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(W0:B->bool) IN frag_support D` THENL
   [MP_TAC(ISPECL
     [`dest_frag (D:(B->bool)frag)`;
      `isum {W | W IN frag_support D /\ (pm:(B->bool)->C) W = y}
            (dest_frag D)`;
      `{W | W IN frag_support D /\ (pm:(B->bool)->C) W = y}`]
     ISUM_POS_BOUND) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support (D:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `W0:B->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `curve_ord l (W0:B->bool) (x:B) = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `~((W0:B->bool) IN frag_support D)` THEN
      ASM_SIMP_TAC[frag_support; IN_ELIM_THM];
      ASM_REWRITE_TAC[]]]);;

(* If x has not the value c at the place w, then x - c is not 0 and its      *)
(* order at w is not positive; it is negative when x is not in w.            *)
let CURVE_NOT_HAS_VALUE_ORD = prove
 (`!k l (h:A->B) w x c.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ c IN ring_carrier k /\
        ~(x IN w /\ (x = h c \/ &0 < curve_ord l w (ring_sub l x (h c))))
        ==> ~(ring_sub l x (h c) = ring_0 l) /\
            curve_ord l w (ring_sub l x (h c)) <= &0 /\
            (~(x IN w) ==> curve_ord l w (ring_sub l x (h c)) < &0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "wp xc cc nv" THEN
  USE_THEN "wp" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) c IN w /\ h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [USE_THEN "nv" MP_TAC THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; INT_NOT_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l (x:B) ((h:A->B) c) IN w)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((x:B) IN w)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) = ring_add l (ring_sub l x ((h:A->B) c)) (h c)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_sub; GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG;
                   RING_ADD_RZERO];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (ring_sub l (x:B) ((h:A->B) c)) < &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_sub l (x:B) ((h:A->B) c) IN w)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_sub l (x:B) ((h:A->B) c) IN w)` THEN
  ASM_REWRITE_TAC[]);;

(* At a place of degree 1 a function of the place has its evaluation as its  *)
(* value.                                                                    *)
let CURVE_HAS_VALUE_EXISTS = prove
 (`!k l (h:A->B) w f.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\ f IN ring_carrier l /\ f IN w
     ==> f IN w /\
         (f = h (curve_eval (k,l) h w f) \/
          &0 < curve_ord l w (ring_sub l f (h (curve_eval (k,l) h w f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `curve_eval ((k:A ring),(l:B ring)) (h:A->B) w f`]
    CURVE_HAS_VALUE_EQ_EVAL) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The node integers at w: a subring of the field of level N q that holds    *)
(* the constants of v, with the two residue maps as ring homomorphisms.      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_INTEGERS_RING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w.
     field k /\ field kr /\ ~(N = 0) /\ IMAGE res v = ring_carrier kr /\
     v SUBSET ring_carrier k0 /\
     prolongation_tuple k k0 hq q N v red (kr,res)
         (redbar,iota,(w1,r1),(w2,r2))
     ==> prolong_tuple_node_integers k0 hq q N sp w1 w2 w subring_of
         (modular_function_field_bar k0 hq (N * q)) /\
         (!c. c IN v
              ==> laurent_const k0 c IN prolong_tuple_node_integers k0 hq q N
                  sp w1 w2 w /\
                  iota(r1(laurent_const k0 c)) = laurent_const k (red c) /\
                  iota(r2(laurent_const k0 c)) = laurent_const k (red c)) /\
         ring_homomorphism (subring_generated (modular_function_field_bar k0 hq
             (N * q)) (prolong_tuple_node_integers k0 hq q N sp w1 w2
             w),x0_function_field k N)
                           (iota o r1) /\
         ring_homomorphism (subring_generated (modular_function_field_bar k0 hq
             (N * q)) (prolong_tuple_node_integers k0 hq q N sp w1 w2
             w),x0_function_field k N)
                           (iota o r2)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk fkr nz ires vl pt" THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_RESIDUE_HOMS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fFB fXK s1 s2 v1 v2 h1 h2" THEN
  SUBGOAL_THEN `!c. c IN v ==> (c:B) IN ring_carrier k0`
  (LABEL_TAC "vc") THENL
   [USE_THEN "vl" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `prolong_tuple_node_integers (k0:B ring) hq q N
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
         (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
         (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
      INTERS (w1 INSERT w2 INSERT
              {U | curve_place ((k0:B ring),modular_function_field_bar (k0:B
                  ring) hq (N * q)) (laurent_const k0) U /\
                  place_spec_reduce_fst (k0:B ring) hq N q
                  (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                  ((((1->num)->A)#((1->num)->A)->bool)->bool)) U = w})`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
         `x:((1->num)->B)#((1->num)->B)->bool` THEN
      REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_INTERS; IN_INSERT;
                  IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_OF_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP o CONJUNCT1) THEN
    SIMP_TAC[];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
        `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`; `c:B`]
        X0NQ_TUPLE_RESIDUE_CONSTANT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED_MONO THEN
    EXISTS_TAC `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
        ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    SIMP_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED_MONO THEN
    EXISTS_TAC `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
        ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE ORDER LAW AT A NODE INTEGER. Let w be an affine place of              *)
(* x0_function_field k N with Frobenius(Frobenius w) = w and gx a node
    *)
(* integer at w whose two residues are not 0. The sum of the order of the    *)
(* first residue at w and of the second at Frobenius w is the coefficient at *)
(* w of the image of the divisor of gx under the first reduction; gx is
    *)
(* regular at the places over w, so the sum is not negative and it is at     *)
(* least the order of gx at each place over w.
    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_INTEGER_ORDER_BOUNDS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w gx.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
         is_affine_geom_place k N w /\ IMAGE (FST(arith_frob_c k q N)) (IMAGE
         (FST(arith_frob_c k q N)) w) = w /\
     gx IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
     ~(iota(r1 gx) = ring_0(x0_function_field k N)) /\ ~(iota(r2 gx) =
         ring_0(x0_function_field k N))
     ==> &0 <= curve_ord (x0_function_field k N) w (iota(r1 gx)) +
               curve_ord (x0_function_field k N) (IMAGE (FST(arith_frob_c k q
                   N)) w) (iota(r2 gx)) /\
         (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) W /\ place_spec_reduce_fst k0 hq N q sp W = w
              ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W gx <=
                  curve_ord (x0_function_field k N) w (iota(r1 gx)) +
                  curve_ord (x0_function_field k N) (IMAGE (FST(arith_frob_c k
                      q N)) w) (iota(r2 gx)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac ol wp aff fr2 gn nz1 nz2" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` (LABEL_TAC "pk") THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` (LABEL_TAC "nq") THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_RESIDUE_HOMS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fFB fXK s1 s2 v1 v2 h1 h2" THEN
  USE_THEN "pt" (fun th ->
    LABEL_TAC "t3" (el 2 (CONJUNCTS(GEN_REWRITE_RULE I
      [PROLONGATION_TUPLE] th)))) THEN
  USE_THEN "gn" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS;
                                    IN_ELIM_THM] th) in
    LABEL_TAC "g1" (el 0 cs) THEN LABEL_TAC "g2" (el 1 cs) THEN
    LABEL_TAC "greg" (el 2 cs)) THEN
  SUBGOAL_THEN `(gx:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
      (LABEL_TAC "gF") THENL
   [USE_THEN "s1" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* gx, r1 gx and r2 gx are not 0 *)
  SUBGOAL_THEN `~((gx:((1->num)->B)#((1->num)->B)->bool) =
      ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))` (LABEL_TAC
      "gz") THENL
   [DISCH_TAC THEN REMOVE_THEN "nz1" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "h1" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) gx = ring_0(x0_function_field_full
       (kr:C ring) N)) /\
    ~((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) gx = ring_0(x0_function_field_full
        (kr:C ring) N))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nf1") (LABEL_TAC "nf2")) THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "nz1" MP_TAC; REMOVE_THEN "nz2" MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "t3" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the divisor of gx *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `gx:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "Dg")
     (CONJUNCTS_THEN2 (LABEL_TAC "Dc") (K ALL_TAC)))) THEN
  (* the Frobenius image of w, as the Frobenius map on places *)
  SUBGOAL_THEN
   `IMAGE (FST(arith_frob_c (k:A ring) q N)) w = frob_on_places_geom_level k q
       N (w:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    frob_on_places_geom_level k q N (frob_on_places_geom_level k q N w) = w`
  (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "ff2")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `IMAGE (FST(arith_frob_c (k:A
       ring) q N)) w`]
      ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      X0NQ_ARITH_FROB_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]);
    ALL_TAC] THEN
  (* the order law at w *)
  REMOVE_THEN "ol" (MP_TAC o
    SPECL [`gx:((1->num)->B)#((1->num)->B)->bool`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
    GEN_REWRITE_RULE I [PROLONG_TUPLE_ORDER_LAW_FIXED]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`;
    `place_spec_reduce_fst (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
        `gx:((1->num)->B)#((1->num)->B)->bool`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_DIVISOR_IMAGE_COEFF_BOUNDS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SHIFT BY A CONSTANT. Let f be a node integer at w and c in v such     *)
(* that neither the first residue of f has the value red c at w nor the      *)
(* second at Frobenius w. The two residues of f - c are then not 0 and of    *)
(* order <= 0, so by the order law both orders are 0: the residues of f are  *)
(* regular at w and at Frobenius w, and f has not the value c at a place     *)
(* over w.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_INTEGER_SHIFT_REGULAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w f c.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
         is_affine_geom_place k N w /\ IMAGE (FST(arith_frob_c k q N)) (IMAGE
         (FST(arith_frob_c k q N)) w) = w /\
     f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\ c IN v /\
     ~(((iota(r1 f)) IN w /\ ((iota(r1 f)) = laurent_const k (red c) \/ &0 <
         curve_ord (x0_function_field k N) w (ring_sub (x0_function_field k N)
         (iota(r1 f)) (laurent_const k (red c)))))) /\
     ~(((iota(r2 f)) IN (IMAGE (FST(arith_frob_c k q N)) w) /\ ((iota(r2 f)) =
         laurent_const k (red c) \/ &0 < curve_ord (x0_function_field k N)
         (IMAGE (FST(arith_frob_c k q N)) w) (ring_sub (x0_function_field k N)
         (iota(r2 f)) (laurent_const k (red c))))))
     ==> iota(r1 f) IN w /\ iota(r2 f) IN IMAGE (FST(arith_frob_c k q N)) w /\
         (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) W /\ place_spec_reduce_fst k0 hq N q sp W = w
             ==> ~((f IN W /\ (f = laurent_const k0 c \/ &0 < curve_ord
             (modular_function_field_bar k0 hq (N * q)) W (ring_sub
             (modular_function_field_bar k0 hq (N * q)) f (laurent_const k0
             c))))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac ol wp aff fr2 fn cv nv1 nv2" THEN
  USE_THEN "vlo" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsr") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  USE_THEN "vsr" (LABEL_TAC "vl" o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `red:B->A`; `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`; `kr:C ring`; `res:B->C`;
        `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
    `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0NQ_NODE_INTEGERS_RING) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "nis cst hn1 hn2" THEN
  REMOVE_THEN "cst" (MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cN")
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))) THEN
  (* the node integer f - c and its residues *)
  SUBGOAL_THEN `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) f
      (laurent_const (k0:B ring) c) IN prolong_tuple_node_integers (k0:B ring)
      hq q N (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  (LABEL_TAC "gN") THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_const (k0:B ring) c`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "rg1") THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_const (k0:B ring) c`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "rg2") THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f) IN
       ring_carrier(x0_function_field (k:A ring) N) /\
       (iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r2:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f) IN
       ring_carrier(x0_function_field (k:A ring) N) /\
    laurent_const (k:A ring) ((red:B->A) c) IN ring_carrier(x0_function_field
        (k:A ring) N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ic1") (CONJUNCTS_THEN2 (LABEL_TAC "ic2")
    (LABEL_TAC "kc"))) THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
         hq (N * q)) (prolong_tuple_node_integers (k0:B ring) hq q N
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
         (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
         (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
         (w:(((1->num)->A)#((1->num)->A)->bool)->bool))`; `x0_function_field
         (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`;
                        `f:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
          hq (N * q)) (prolong_tuple_node_integers (k0:B ring) hq q N
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))
          (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool))`; `x0_function_field
          (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`;
                        `f:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
          hq (N * q)) (prolong_tuple_node_integers (k0:B ring) hq q N
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))
          (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool))`; `x0_function_field
          (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`; `laurent_const
                        (k0:B ring) c`]
        RING_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:B->A) c IN ring_carrier k` (LABEL_TAC "rcc") THENL
   [MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `k:A ring`;
                   `red:B->A`; `c:B`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_ARITH_FROB_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wp2") THEN
  (* the residues of f - c are not 0 and have order <= 0 *)
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) f)`; `(red:B->A) c`]
                     CURVE_NOT_HAS_VALUE_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y1z")
    (CONJUNCTS_THEN2 (LABEL_TAC "y1o") (LABEL_TAC "y1p"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`; `IMAGE (FST(arith_frob_c (k:A ring) q N)) w`;
                 `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) f)`; `(red:B->A) c`]
                     CURVE_NOT_HAS_VALUE_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y2z")
    (CONJUNCTS_THEN2 (LABEL_TAC "y2o") (LABEL_TAC "y2p"))) THEN
  (* the order law at f - c *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `ring_sub
      (modular_function_field_bar (k0:B ring) hq (N * q)) f (laurent_const
      (k0:B ring) c)`]
    X0NQ_NODE_INTEGER_ORDER_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "sum zb" THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> USE_THEN "y1p" (MP_TAC o C MP th)) THEN
    USE_THEN "y2o" MP_TAC THEN USE_THEN "sum" MP_TAC THEN INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> USE_THEN "y2p" (MP_TAC o C MP th)) THEN
    USE_THEN "y1o" MP_TAC THEN USE_THEN "sum" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Wp") (LABEL_TAC "Wr")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fW")
    (DISJ_CASES_THEN2 (LABEL_TAC "feq") (LABEL_TAC "fpos"))) THENL
   [REMOVE_THEN "y1z" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    REMOVE_THEN "zb" (MP_TAC o SPEC
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fpos" MP_TAC THEN
    USE_THEN "y1o" MP_TAC THEN USE_THEN "y2o" MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE VALUES OF A NODE INTEGER AT THE PLACES OVER w LIE IN v. If the value  *)
(* b of f at a place W over w were not in v, then 1/b would lie in v and     *)
(* reduce to 0, the node integer 1 - f/b would have both residues 1 and a    *)
(* zero at W: against the order law.                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_INTEGER_VALUE_INTEGRAL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w f W b.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
         is_affine_geom_place k N w /\ IMAGE (FST(arith_frob_c k q N)) (IMAGE
         (FST(arith_frob_c k q N)) w) = w /\
     f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\ curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q sp W = w /\
     b IN ring_carrier k0 /\ (f IN W /\ (f = laurent_const k0 b \/ &0 <
         curve_ord (modular_function_field_bar k0 hq (N * q)) W (ring_sub
         (modular_function_field_bar k0 hq (N * q)) f (laurent_const k0 b))))
     ==> b IN v`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac ol wp aff fr2 fn Wp Wr bc hvb" THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "bn") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  USE_THEN "vlo" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsr") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  USE_THEN "vsr" (LABEL_TAC "vl" o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "t1" (el 0 cs) THEN LABEL_TAC "t2" (el 1 cs) THEN
    LABEL_TAC "t5" (el 4 cs)) THEN
  (* b is not 0; 1/b lies in v and reduces to 0 *)
  SUBGOAL_THEN `~(b = ring_0 (k0:B ring))` (LABEL_TAC "bz") THENL
   [DISCH_TAC THEN REMOVE_THEN "bn" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (k0:B ring) b IN v /\ ring_inv (k0:B ring) b IN ring_carrier k0 /\
    ring_mul k0 (ring_inv (k0:B ring) b) b = ring_1 k0 /\ (red:B->A) (ring_inv
        (k0:B ring) b) = ring_0 k`
  (CONJUNCTS_THEN2 (LABEL_TAC "iv") (CONJUNCTS_THEN2 (LABEL_TAC "ic")
    (CONJUNCTS_THEN2 (LABEL_TAC "ibb") (LABEL_TAC "ri")))) THENL
   [MATCH_MP_TAC(TAUT
     `p /\ q /\ r /\ (p ==> s) ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "vs" (MP_TAC o SPEC `b:B` o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [valuation_subring]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_INV];
      MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `red:B->A`;
                     `kr:C ring`; `res:B->C`; `redbar:C->A`]
        X0NQ_RED_KERNEL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_inv (k0:B ring) b`)
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]];
    ALL_TAC] THEN
  (* the ring of node integers; the constant 1/b in it, with residues 0 *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `red:B->A`; `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`; `kr:C ring`; `res:B->C`;
        `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
    `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0NQ_NODE_INTEGERS_RING) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "nis cst hn1 hn2" THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  SUBGOAL_THEN `laurent_const (k:A ring) (ring_0 k) = ring_0 (x0_function_field
      (k:A ring) N)`
  (LABEL_TAC "k0z") THENL
   [USE_THEN "fe" MP_TAC THEN
    SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  REMOVE_THEN "cst" (MP_TAC o SPEC `ring_inv (k0:B ring) b`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cN")
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))) THEN
  (* the node integer 1 - f/b: both residues are 1 *)
  SUBGOAL_THEN `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
      (ring_1 (modular_function_field_bar (k0:B ring) hq (N * q))) (ring_mul
      (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const (k0:B
      ring) (ring_inv (k0:B ring) b)) f) IN prolong_tuple_node_integers (k0:B
      ring) hq q N (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)` (LABEL_TAC "gN") THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "sb1" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "in1" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "on1" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "ml1" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "sb2" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `prolong_tuple_node_integers (k0:B ring) hq q N
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "in2" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "on2" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "ml2" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) (ring_sub
       (modular_function_field_bar (k0:B ring) hq (N * q)) (ring_1
       (modular_function_field_bar (k0:B ring) hq (N * q))) (ring_mul
       (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const (k0:B
       ring) (ring_inv (k0:B ring) b)) f))) = ring_1 (x0_function_field (k:A
       ring) N) /\
       (iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r2:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) (ring_sub
       (modular_function_field_bar (k0:B ring) hq (N * q)) (ring_1
       (modular_function_field_bar (k0:B ring) hq (N * q))) (ring_mul
       (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const (k0:B
       ring) (ring_inv (k0:B ring) b)) f))) = ring_1 (x0_function_field (k:A
       ring) N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rg1") (LABEL_TAC "rg2")) THENL
   [ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_MUL; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_RESIDUE_HOMS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fFB fXK s1 s2 v1 v2 h1 h2" THEN
  SUBGOAL_THEN `~(ring_1 (x0_function_field (k:A ring) N) = ring_0
      (x0_function_field (k:A ring) N))` (LABEL_TAC "n10") THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  (* the orders of 1 at w and at Frobenius w *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_ARITH_FROB_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wp2") THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_ORD_1)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "o1") THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `IMAGE (FST(arith_frob_c (k:A ring) q N)) w`] CURVE_ORD_1)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "o2") THEN
  (* the order law: 1 - f/b has no zero at W *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `ring_sub
      (modular_function_field_bar (k0:B ring) hq (N * q)) (ring_1
      (modular_function_field_bar (k0:B ring) hq (N * q))) (ring_mul
      (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const (k0:B
      ring) (ring_inv (k0:B ring) b)) f)`]
    X0NQ_NODE_INTEGER_ORDER_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` o
      CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zb") THEN
  (* the constants of the field of level N q *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "feb") THEN
  SUBGOAL_THEN
   `ring_homomorphism((k0:B ring),modular_function_field_bar (k0:B ring) hq (N
       * q)) (laurent_const k0)`
  (LABEL_TAC "hc") THENL
   [USE_THEN "feb" MP_TAC THEN SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) b IN ring_carrier(modular_function_field_bar
       (k0:B ring) hq (N * q)) /\ laurent_const (k0:B ring) (ring_inv (k0:B
       ring) b) IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N *
       q)) /\
    (f:((1->num)->B)#((1->num)->B)->bool) IN
        ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cbc") (CONJUNCTS_THEN2 (LABEL_TAC "cic")
    (LABEL_TAC "fF"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k0:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k0:B ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "nis" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_const (k0:B ring) (ring_inv (k0:B ring) b)) (laurent_const (k0:B
      ring) b) = ring_1 (modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "cm") THENL
   [USE_THEN "hc" (fun th ->
      MP_TAC(SPECL [`ring_inv (k0:B ring) b`; `b:B`] (MATCH_MP
          RING_HOMOMORPHISM_MUL th)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> REWRITE_TAC[SYM t2; t1]));
    ALL_TAC] THEN
  ASM_CASES_TAC `(f:((1->num)->B)#((1->num)->B)->bool) = laurent_const (k0:B
      ring) b` THENL
   [(* f = b: then the constant b lies in w1, so b lies in v *)
    POP_ASSUM(LABEL_TAC "feq") THEN
    REMOVE_THEN "bn" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "t5" (MP_TAC o SPEC `b:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    USE_THEN "bc" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "feq" (SUBST1_TAC o SYM) THEN
    USE_THEN "fn" MP_TAC THEN
    REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "fne") THEN
  REMOVE_THEN "hvb" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fW") (LABEL_TAC "fpos")) THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) f
       (laurent_const (k0:B ring) b) IN ring_carrier(modular_function_field_bar
       (k0:B ring) hq (N * q)) /\
    ~(ring_sub (modular_function_field_bar (k0:B ring) hq (N * q)) f
        (laurent_const (k0:B ring) b) = ring_0 (modular_function_field_bar
        (k0:B ring) hq (N * q))) /\
    ~(laurent_const (k0:B ring) (ring_inv (k0:B ring) b) = ring_0
        (modular_function_field_bar (k0:B ring) hq (N * q)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2 (LABEL_TAC "yz")
    (LABEL_TAC "ciz"))) THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_TAC THEN
    REMOVE_THEN "cm" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* 1 - f/b = -(1/b)(f - b) has the order of f - b at W *)
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring) (ring_inv (k0:B ring) b)`;
      `f:((1->num)->B)#((1->num)->B)->bool`; `laurent_const (k0:B ring) b`]
      (RING_RULE
   `!r c f b:A.
        c IN ring_carrier r /\ f IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r c b = ring_1 r
            ==> ring_sub r (ring_1 r) (ring_mul r c f) =
                ring_neg r (ring_mul r c (ring_sub r f b))`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gid") THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `ring_inv (k0:B
                     ring) b`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "oc") THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `laurent_const
                     (k0:B ring) (ring_inv (k0:B ring) b)`; `ring_sub
                     (modular_function_field_bar (k0:B ring) hq (N * q)) f
                     (laurent_const (k0:B ring) b)`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "om") THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
                     (laurent_const (k0:B ring) (ring_inv (k0:B ring) b))
                     (ring_sub (modular_function_field_bar (k0:B ring) hq (N *
                     q)) f (laurent_const (k0:B ring) b))`]
    CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(LABEL_TAC "on") THEN
  REMOVE_THEN "zb" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fpos" MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE TWO RESIDUES OF A NODE INTEGER ARE REGULAR, AND THE VALUES OVER w     *)
(* REDUCE TO ONE OF THEIR TWO VALUES. Let w be an affine place of            *)
(* x0_function_field k N with Frobenius(Frobenius w) = w, and let the tuple  *)
(* have the order law at fixed places. For a node integer f at w: the first  *)
(* residue has a value a at w, the second a value a' at Frobenius w, and     *)
(* every value b of f at a place over w lies in v with red b = a or          *)
(* red b = a'. (That a = a' is not shown here.)                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_RESIDUES_REGULAR_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
         is_affine_geom_place k N w /\
     IMAGE (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w) = w
     ==> !f. f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w
             ==> ?a a'. a IN ring_carrier k /\ a' IN ring_carrier k /\
                        ((iota(r1 f)) IN w /\ ((iota(r1 f)) = laurent_const k a
                        \/ &0 < curve_ord (x0_function_field k N) w (ring_sub
                        (x0_function_field k N) (iota(r1 f)) (laurent_const k
                        a)))) /\
                        ((iota(r2 f)) IN (IMAGE (FST(arith_frob_c k q N)) w) /\
                        ((iota(r2 f)) = laurent_const k a' \/ &0 < curve_ord
                        (x0_function_field k N) (IMAGE (FST(arith_frob_c k q
                        N)) w) (ring_sub (x0_function_field k N) (iota(r2 f))
                        (laurent_const k a')))) /\
                        !W b. curve_place (k0,modular_function_field_bar k0 hq
                        (N * q)) (laurent_const k0) W /\ place_spec_reduce_fst
                        k0 hq N q sp W = w /\
                              b IN ring_carrier k0 /\ (f IN W /\ (f =
                        laurent_const k0 b \/ &0 < curve_ord
                        (modular_function_field_bar k0 hq (N * q)) W (ring_sub
                        (modular_function_field_bar k0 hq (N * q)) f
                        (laurent_const k0 b))))
                              ==> b IN v /\ (red b = a \/ red b = a')`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac ol wp aff fr2" THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_THEN(LABEL_TAC
      "fn") THEN
  USE_THEN "vlo" (fun th -> LABEL_TAC "vs"
    (CONJUNCT1(GEN_REWRITE_RULE I [valuation_lies_over] th))) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsr") THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  USE_THEN "vsr" (LABEL_TAC "vl" o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_0 (k0:B ring) IN v /\ ring_1 k0 IN v`
  (CONJUNCTS_THEN2 (LABEL_TAC "z0") (LABEL_TAC "z1")) THENL
   [ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rc" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "r1" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "r0" (el 2 (CONJUNCTS th))) THEN
  (* the two residues, the two places *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `red:B->A`; `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`; `kr:C ring`; `res:B->C`;
        `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
    `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0NQ_NODE_INTEGERS_RING) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "nis cst hn1 hn2" THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f) IN
       ring_carrier(x0_function_field (k:A ring) N) /\
       (iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r2:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f) IN
       ring_carrier(x0_function_field (k:A ring) N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ic1") (LABEL_TAC "ic2")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
         hq (N * q)) (prolong_tuple_node_integers (k0:B ring) hq q N
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
         (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
         (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
         (w:(((1->num)->A)#((1->num)->A)->bool)->bool))`; `x0_function_field
         (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`;
                        `f:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
          hq (N * q)) (prolong_tuple_node_integers (k0:B ring) hq q N
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))
          (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool))`; `x0_function_field
          (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`;
                        `f:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  SUBGOAL_THEN `ring_homomorphism((k:A ring),x0_function_field (k:A ring) N)
      (laurent_const k)`
  (LABEL_TAC "hk") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_ARITH_FROB_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wp2") THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dg1") THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `IMAGE (FST(arith_frob_c (k:A ring) q N))
      w`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dg2") THEN
  (* a function has not both values 0 and 1 at a place *)
  SUBGOAL_THEN
   `~((((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) IN w /\
       (((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (ring_0 (k:A
       ring)) \/ &0 < curve_ord (x0_function_field k N) w (ring_sub
       (x0_function_field k N)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (ring_0 (k:A
       ring)))))) /\
      (((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) IN w /\
          (((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (ring_1
          (k:A ring)) \/ &0 < curve_ord (x0_function_field k N) w (ring_sub
          (x0_function_field k N)
          ((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (ring_1
          (k:A ring))))))) /\
    ~((((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) IN (IMAGE (FST(arith_frob_c
        (k:A ring) q N)) w) /\
        (((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (ring_0 (k:A
        ring)) \/ &0 < curve_ord (x0_function_field k N) (IMAGE
        (FST(arith_frob_c (k:A ring) q N)) w) (ring_sub (x0_function_field k N)
        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (ring_0 (k:A
        ring)))))) /\
      (((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r2:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) IN (IMAGE (FST(arith_frob_c
          (k:A ring) q N)) w) /\
          (((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r2:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (ring_1
          (k:A ring)) \/ &0 < curve_ord (x0_function_field k N) (IMAGE
          (FST(arith_frob_c (k:A ring) q N)) w) (ring_sub (x0_function_field k
          N)
          ((iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
          ((r2:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (ring_1
          (k:A ring)))))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nb1") (LABEL_TAC "nb2")) THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
         `laurent_const (k:A ring)`;
                     `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`; `ring_0 (k:A
                        ring)`;
                     `ring_1 (k:A ring)`] CURVE_HAS_VALUE_UNIQUE);
      MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
          `laurent_const (k:A ring)`;
                     `IMAGE (FST(arith_frob_c (k:A ring) q N)) w`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`; `ring_0 (k:A
                        ring)`;
                     `ring_1 (k:A ring)`] CURVE_HAS_VALUE_UNIQUE)] THEN
    ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* the first residue is regular at w: shift by 0 or by 1 *)
  SUBGOAL_THEN
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)) f) IN
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)` (LABEL_TAC "m1") THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "nm") THEN
    REMOVE_THEN "nb2" MP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [DE_MORGAN_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "nq")) THENL
     [MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
         `v:B->bool`; `m:B->bool`; `red:B->A`;
         `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
         `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
         `res:B->C`; `redbar:C->A`;
         `(iota:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))`;
         `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
         `(r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
         `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
         `(r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
         `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
         `f:((1->num)->B)#((1->num)->B)->bool`;
                     `ring_0 (k0:B ring)`] X0NQ_NODE_INTEGER_SHIFT_REGULAR);
      MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
          `v:B->bool`; `m:B->bool`; `red:B->A`;
          `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
          `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C
          ring`; `res:B->C`; `redbar:C->A`;
          `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))`;
          `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
          `(r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool))`;
          `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
          `(r2:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool))`;
          `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `f:((1->num)->B)#((1->num)->B)->bool`;
                     `ring_1 (k0:B ring)`] X0NQ_NODE_INTEGER_SHIFT_REGULAR)]
                        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the second residue is regular at Frobenius w *)
  SUBGOAL_THEN
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)) f) IN IMAGE (FST(arith_frob_c (k:A
      ring) q N)) w` (LABEL_TAC "m2") THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "nm") THEN REMOVE_THEN "m1" (K ALL_TAC) THEN
    REMOVE_THEN "nb1" MP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [DE_MORGAN_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "np")) THENL
     [MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
         `v:B->bool`; `m:B->bool`; `red:B->A`;
         `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
         `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
         `res:B->C`; `redbar:C->A`;
         `(iota:(((1->num)->C)#((1->num)->C)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))`;
         `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
         `(r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
         `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
         `(r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
         `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
         `f:((1->num)->B)#((1->num)->B)->bool`;
                     `ring_0 (k0:B ring)`] X0NQ_NODE_INTEGER_SHIFT_REGULAR);
      MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
          `v:B->bool`; `m:B->bool`; `red:B->A`;
          `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
          `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C
          ring`; `res:B->C`; `redbar:C->A`;
          `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))`;
          `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
          `(r1:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool))`;
          `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
          `(r2:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->C)#((1->num)->C)->bool))`;
          `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `f:((1->num)->B)#((1->num)->B)->bool`;
                     `ring_1 (k0:B ring)`] X0NQ_NODE_INTEGER_SHIFT_REGULAR)]
                        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* their values a, a' *)
  SUBGOAL_THEN
   `(((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) IN w /\
       (((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (curve_eval
       ((k:A ring),x0_function_field (k:A ring) N) (laurent_const k)
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f))) \/ &0 < curve_ord
       (x0_function_field k N) w (ring_sub (x0_function_field k N)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (curve_eval
       ((k:A ring),x0_function_field (k:A ring) N) (laurent_const k)
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f))))))) /\
    (((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) IN (IMAGE (FST(arith_frob_c
        (k:A ring) q N)) w) /\
        (((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k (curve_eval
        ((k:A ring),x0_function_field (k:A ring) N) (laurent_const k) (IMAGE
        (FST(arith_frob_c (k:A ring) q N)) w)
        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f))) \/ &0 < curve_ord
        (x0_function_field k N) (IMAGE (FST(arith_frob_c (k:A ring) q N)) w)
        (ring_sub (x0_function_field k N)
        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k (curve_eval
        ((k:A ring),x0_function_field (k:A ring) N) (laurent_const k) (IMAGE
        (FST(arith_frob_c (k:A ring) q N)) w)
        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)))))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hva") (LABEL_TAC "hvc")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
         `laurent_const (k:A ring)`;
                     `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`]
                        CURVE_HAS_VALUE_EXISTS);
      MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
          `laurent_const (k:A ring)`;
                     `IMAGE (FST(arith_frob_c (k:A ring) q N)) w`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`]
                        CURVE_HAS_VALUE_EXISTS)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`curve_eval ((k:A ring),x0_function_field (k:A ring) N)
      (laurent_const k) (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
      ((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)) f))`; `curve_eval ((k:A
      ring),x0_function_field (k:A ring) N) (laurent_const k) (IMAGE
      (FST(arith_frob_c (k:A ring) q N)) w)
      ((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)) f))`] THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  MAP_EVERY X_GEN_TAC [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `b:B`]
      THEN
  INTRO_TAC "Wp Wr bc hvb" THEN
  (* the value b lies in v *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `f:((1->num)->B)#((1->num)->B)->bool`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `b:B`] X0NQ_NODE_INTEGER_VALUE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bv") THEN
  ASM_REWRITE_TAC[] THEN
  (* red b is a or a': else shift by b *)
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "na") (LABEL_TAC "nc")) THEN
  SUBGOAL_THEN `(red:B->A) b IN ring_carrier k` (LABEL_TAC "rbc") THENL
   [USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) IN w /\
       (((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k ((red:B->A)
       b) \/ &0 < curve_ord (x0_function_field k N) w (ring_sub
       (x0_function_field k N)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k ((red:B->A)
       b)))))) /\
    ~((((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) IN (IMAGE (FST(arith_frob_c
        (k:A ring) q N)) w) /\
        (((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k ((red:B->A)
        b) \/ &0 < curve_ord (x0_function_field k N) (IMAGE (FST(arith_frob_c
        (k:A ring) q N)) w) (ring_sub (x0_function_field k N)
        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k ((red:B->A)
        b))))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nh1") (LABEL_TAC "nh2")) THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
         `laurent_const (k:A ring)`;
                     `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`; `(red:B->A)
                        b`;
                     `curve_eval ((k:A ring),x0_function_field (k:A ring) N)
                        (laurent_const k)
                        (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
                        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f))`]
                        CURVE_HAS_VALUE_UNIQUE);
      MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
          `laurent_const (k:A ring)`;
                     `IMAGE (FST(arith_frob_c (k:A ring) q N)) w`;
                        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f)`; `(red:B->A)
                        b`;
                     `curve_eval ((k:A ring),x0_function_field (k:A ring) N)
                        (laurent_const k) (IMAGE (FST(arith_frob_c (k:A ring) q
                        N)) w)
                        ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                        ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)) f))`]
                        CURVE_HAS_VALUE_UNIQUE)] THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `f:((1->num)->B)#((1->num)->B)->bool`; `b:B`]
    X0NQ_NODE_INTEGER_SHIFT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_noderesidues_saved_interface;;
type_invention_error := mg_x0model_noderesidues_saved_tie;;
